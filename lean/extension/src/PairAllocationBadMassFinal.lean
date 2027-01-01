import PairAllocationExceptionOnly
namespace Vale.CompanionSmall
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
local instance : DecidablePred (fun p:Prop=>p) := Classical.propDecidable
theorem random_small_badMass_bound (d:ℕ) (hd:2≤d) (D₀:ℝ) (hD:1≤D₀) :
    ∃ c m₀:ℝ,0<c ∧ 1≤m₀ ∧ ∀ n r t:ℕ,
      Vale.Companion.SmallRange d n r t D₀ 1 m₀ →
      Vale.Companion.cubePlacementMeasure d n
      {P| Real.exp (-c*n/40)<badMass (r:=r) (t:=t) P (Vale.Companion.excess n r t) c}
      ≤ENNReal.ofReal (Real.exp (-c*n/40)) := by
  obtain ⟨c,hc,N,hbad⟩:=actual_allocation_many_bad d hd (10*D₀) (by linarith)
  let m₁:=max (N:ℝ) (20/c)
  let m₀:=max (64*D₀^2) (max 1 m₁)
  refine ⟨c,m₀,hc,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro n r t hsmall
  let m:=Vale.Companion.mean n r
  let s:=Vale.Companion.excess n r t
  let ε:=Real.exp (-c*n/40)
  let ν:=Vale.Companion.cubePlacementMeasure d n
  let B (a:Fin n→Fin (r/2+1)):Set (Fin n→Vale.Companion.Point d):=badAllocationEvent (t:=t) a s c
  have hr:=hsmall.2.1
  have hrpos:0<r:=by omega
  letI : Nonempty (Fin r):=⟨⟨0,hrpos⟩⟩
  have hm1 : m₁≤m := (le_max_right _ _).trans ((le_max_right _ _).trans hsmall.2.2.1)
  have hm : 0≤m := by dsimp [m,Vale.Companion.mean];positivity
  have hmr : m*(r:ℝ)=n := by
    dsimp [m,Vale.Companion.mean]
    field_simp
  have hν : ν=Measure.pi (fun _:Fin n=>pointCubeMeasure d):=cube_placement_product d n
  letI : IsProbabilityMeasure ν:=hν ▸ inferInstance
  have hBE (a:Fin n→Fin (r/2+1)) : ν (B a)≤ENNReal.ofReal (Real.exp (-c*n/20)) := by
    obtain ⟨hs,hrange⟩:=allocated_pair_range hd D₀ m₁ hD a hsmall
    refine (hbad a (goodAllocatedPairs a t s) (10*s) m (r/10+1) (by positivity) hm ?_).trans ?_
    · intro j hj
      obtain ⟨hmlo,_,hM,hpos,_,hlow,hhigh⟩:=hrange j hj
      exact ⟨by exact_mod_cast (le_max_left _ _).trans hM,hpos,hmlo,hlow,hhigh⟩
    · exact allocation_exception_exponential hr hc ((le_max_right _ _).trans hm1) hmr
  have hBE' (a:Fin n→Fin (r/2+1)) : ν.real (B a)≤ε^2 := by
    have h := ENNReal.toReal_mono (by simp) (hBE a)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    change ν.real (B a)≤_
    calc
      _ ≤ Real.exp (-c*n/20) := h
      _ = ε^2 := by dsimp [ε];rw [← Real.exp_nat_mul];congr 1;ring
  have hM := allocation_bad_mass_markov ν (@allocationWeight (Fin n) (Fin r) (Fin (r/2+1)) _ _ _ _ pairGroup)
    (allocation_weights_nonneg pairGroup) (allocation_weights_sum pairGroup).le B ε (Real.exp_pos _) hBE'
  exact hM
end
end Vale.CompanionSmall
