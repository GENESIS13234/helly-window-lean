import SharpPackingBridge
import SharpGrowth

namespace Vale.CompanionPacking
open Finset
open scoped Classical
noncomputable section

theorem fiber_sum {N L : ℕ} (F : Finset (Finset (Fin N))) (s : Fin L→Fin N) :
    ∑ T∈F.image (pull s), (fiber F s T).card = F.card := by
  symm
  exact card_eq_sum_card_fiberwise (fun A hA=>mem_image.mpr ⟨A,hA,rfl⟩)

theorem direction_average {N L : ℕ} (F : Finset (Finset (Fin N))) (δ H : ℝ)
    (hδ : 0≤δ) (i : Fin (L+1)) (s : Fin L→Fin N)
    (growth : ((F.image (pull s)).card:ℝ) ≤ H)
    (sep : ∀ A∈F, ∀ B∈F, A≠B→δ*N≤(separation A B).card) :
    δ*(N:ℝ)*((F.card:ℝ)-H)/2 ≤
      ∑ j : Fin N, (directionWeight F (Fin.insertNth i j s) i:ℝ) := by
  classical
  simp only [directionWeight_split,Nat.cast_sum]
  rw [sum_comm]
  let G := F.image (pull s)
  have hf (T : Finset (Fin L)) (hT : T∈G) :
      δ*(N:ℝ)*(((fiber F s T).card:ℝ)-1)/2 ≤
      ∑ j:Fin N, ((min (splitZero (fiber F s T) j) (splitOne (fiber F s T) j):ℕ):ℝ) := by
    have hne := card_pos.mp ((fiber_card_pos_iff F s T).mpr hT)
    exact split_minimum_sum _ _ hδ hne
      (fun A hA B hB hne=>sep A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne)
  calc
    _ ≤ δ*(N:ℝ)*((F.card:ℝ)-G.card)/2 := by
      have h : (G.card:ℝ)≤H := growth
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (mul_nonneg hδ (by positivity)))
        (by norm_num)
    _ = ∑ T∈G, δ*(N:ℝ)*(((fiber F s T).card:ℝ)-1)/2 := by
      rw [←sum_div,←mul_sum,sum_sub_distrib]
      have he := congrArg (fun z:ℕ=>(z:ℝ)) (fiber_sum F s)
      push_cast at he
      change ∑ T∈G, ((fiber F s T).card:ℝ)=F.card at he
      rw [he]
      simp
    _ ≤ _ := sum_le_sum hf

theorem pointwise_weighted_bound {N L v : ℕ} (F : Finset (Finset (Fin N))) (s : Fin L→Fin N)
    (vc : (F.image (pull s)).vcDim≤v) :
    ∑ i : Fin L, directionWeight F s i ≤ v*F.card := by
  change weightedEdges (F.image (pull s)) (fun Z=>(fiber F s Z).card) ≤ _
  rw [←fiber_sum F s]
  exact weightedEdges_bound _ _ _ vc

/-- Sampling with replacement: after summing out an arbitrary coordinate,
the weighted graph bound forces M ≤ 2G when sample length ≥4v/δ. -/
theorem sharp_packing_numeric {N L v : ℕ} (F : Finset (Finset (Fin N)))
    (δ H : ℝ) (hδ : 0<δ) (hN : 0<N) (hv : 0<v)
    (size : 4*(v:ℝ)≤δ*((L+1:ℕ):ℝ))
    (growth : ∀ s : Fin L→Fin N, ((F.image (pull s)).card:ℝ)≤H)
    (vc : ∀ s : Fin (L+1)→Fin N, (F.image (pull s)).vcDim≤v)
    (sep : ∀ A∈F, ∀ B∈F, A≠B→δ*N≤(separation A B).card) :
    (F.card:ℝ) ≤ 2*H := by
  classical
  let M : ℝ := F.card
  let B : ℝ := (N:ℝ)^L
  have hb : 0<B := pow_pos (by exact_mod_cast hN) _
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have byDir (i : Fin (L+1)) :
      B*(δ*(N:ℝ)*(M-H)/2) ≤
      ∑ s : Fin (L+1)→Fin N, (directionWeight F s i:ℝ) := by
    let e := Fin.insertNthEquiv (fun _ : Fin (L+1)=>Fin N) i
    have he : (∑ s : Fin (L+1)→Fin N, (directionWeight F s i:ℝ)) =
        ∑ z : Fin N × (Fin L→Fin N), (directionWeight F (Fin.insertNth i z.1 z.2) i:ℝ) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _=>rfl)
    rw [he,Fintype.sum_prod_type,sum_comm]
    calc
      _ = ∑ _s : Fin L→Fin N, δ*(N:ℝ)*(M-H)/2 := by simp [B]
      _ ≤ _ := sum_le_sum (fun s _=>direction_average F δ H hδ.le i s (growth s) sep)
  have lower : ((L+1:ℕ):ℝ)*B*(δ*(N:ℝ)*(M-H)/2) ≤
      ∑ s : Fin (L+1)→Fin N, ∑ i : Fin (L+1), (directionWeight F s i:ℝ) := by
    rw [sum_comm]
    calc
      _ = ∑ _i : Fin (L+1), B*(δ*(N:ℝ)*(M-H)/2) := by simp; ring
      _ ≤ _ := sum_le_sum (fun i _=>byDir i)
  have upper : (∑ s : Fin (L+1)→Fin N, ∑ i : Fin (L+1), (directionWeight F s i:ℝ)) ≤
      ((N:ℝ)^(L+1))*(v:ℝ)*M := by
    calc
      _ ≤ ∑ _s : Fin (L+1)→Fin N, (v:ℝ)*M := by
        apply sum_le_sum
        intro s _
        dsimp [M]
        exact_mod_cast pointwise_weighted_bound F s (vc s)
      _ = _ := by simp; ring
  have comb := lower.trans upper
  rw [pow_succ] at comb
  change ((L+1:ℕ):ℝ)*B*(δ*(N:ℝ)*(M-H)/2)≤B*(N:ℝ)*(v:ℝ)*M at comb
  have fac : 0<B*(N:ℝ) := mul_pos hb hn
  have hcomb : ((L+1:ℕ):ℝ)*δ*(M-H)/2≤(v:ℝ)*M := by
    apply le_of_mul_le_mul_left _ fac
    convert comb using 1 <;> ring
  by_contra hnM
  have hM : 2*H<M := lt_of_not_ge hnM
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hh : 0≤H := by
    let s : Fin L→Fin N := fun _=>⟨0,hN⟩
    exact (by positivity : 0≤((F.image (pull s)).card:ℝ)).trans (growth s)
  have hm : 0<M-H := by linarith
  have hstrict : 2*(v:ℝ)*M < 4*(v:ℝ)*(M-H) := by
    have h := mul_lt_mul_of_pos_left (show M < 2*(M-H) by linarith) (show 0<2*(v:ℝ) by positivity)
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_right size hm.le
  nlinarith

/-- Optimal exponent v_g from trace growth, with VC bound v separately. -/
theorem sharp_packing {N v g : ℕ} (F : Finset (Finset (Fin N))) (C δ : ℝ)
    (hN : 0<N) (hv : 0<v) (hC : 0≤C) (hδ : 0<δ) (hd1 : δ≤1)
    (growth : PolynomialGrowth F C g)
    (vc : ∀ (L : ℕ) (s : Fin L→Fin N), (F.image (pull s)).vcDim≤v)
    (sep : ∀ A∈F, ∀ B∈F, A≠B→δ*N≤(separation A B).card) :
    (F.card:ℝ) ≤ 2*C*((4*(v:ℝ)+2)/δ)^g := by
  let L := ⌈4*(v:ℝ)/δ⌉₊
  have hlo : 4*(v:ℝ)≤δ*((L+1:ℕ):ℝ) := by
    have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (4*(v:ℝ)/δ))
    push_cast
    nlinarith
  have hhi : (L:ℝ)+1≤(4*(v:ℝ)+2)/δ := by
    apply (le_div_iff₀ hδ).mpr
    have h := Nat.ceil_lt_add_one (show 0≤4*(v:ℝ)/δ by positivity)
    have ht := (lt_div_iff₀ hδ).mp (show (L:ℝ)-1<4*(v:ℝ)/δ by linarith)
    nlinarith
  have hG (s : Fin L→Fin N) : ((F.image (pull s)).card:ℝ)≤C*((4*(v:ℝ)+2)/δ)^g :=
    (growth L s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi _) hC)
  have h := sharp_packing_numeric F δ _ hδ hN hv hlo hG (vc _) sep
  linarith

theorem sharp_actual_trace_net {N v g : ℕ} (F : Finset (Finset (Fin N))) (C δ : ℝ)
    (hN : 0<N) (hv : 0<v) (hC : 0≤C) (hδ : 0<δ) (hd1 : δ≤1)
    (growth : PolynomialGrowth F C g)
    (vc : ∀ (L : ℕ) (s : Fin L→Fin N), (F.image (pull s)).vcDim≤v) :
    ∃ P⊆F, (P.card:ℝ)≤2*C*((4*(v:ℝ)+2)/δ)^g ∧
      ∀ A∈F, ∃ B∈P, (separation A B).card≤δ*N := by
  obtain ⟨P,hsub,hsep,hcover⟩ := maximal_separated_net F δ hδ
  have pg : PolynomialGrowth P C g := by
    intro L s
    exact (Nat.cast_le.mpr (card_le_card (image_subset_image hsub))).trans (growth L s)
  have pv (L : ℕ) (s : Fin L→Fin N) : (P.image (pull s)).vcDim≤v :=
    (vcDim_mono (image_subset_image hsub)).trans (vc L s)
  exact ⟨P,hsub,sharp_packing P C δ hN hv hC hδ hd1 pg pv hsep,hcover⟩

theorem halfspace_optimal_exponent_net {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {N : ℕ} (P : Fin N→V) (δ : ℝ)
    (hN : 0<N) (hδ : 0<δ) (hd1 : δ≤1) :
    let d := Module.finrank ℝ V
    ∃ G⊆halfspaceFamily P, (G.card:ℝ)≤4*(d+1)*((4*((d+1:ℕ):ℝ)+2)/δ)^d ∧
      ∀ A∈halfspaceFamily P, ∃ B∈G, (separation A B).card≤δ*N := by
  dsimp
  have vc (L : ℕ) (s : Fin L→Fin N) :
      ((halfspaceFamily P).image (pull s)).vcDim≤Module.finrank ℝ V+1 :=
    (vcDim_mono (halfspace_pull P s)).trans (halfspace_vcDim (P ∘ s))
  obtain ⟨G,hsub,hcard,hcov⟩ := sharp_actual_trace_net (halfspaceFamily P) _ δ hN
    (Nat.succ_pos (Module.finrank ℝ V)) (by positivity) hδ hd1 (halfspace_sharp_growth P) vc
  exact ⟨G,hsub,by convert hcard using 1 <;> push_cast <;> ring,hcov⟩

end
end Vale.CompanionPacking
