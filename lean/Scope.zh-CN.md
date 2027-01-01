# 窗口论文的完整 Lean 核验范围（v0.5.0）

针对固定容忍度的窗口论文，三条完整主定理均有无条件的证明声明，而不仅是中间引理通过。原稿 PDF、TeX 和每条主定理的数学含义未修改。

| 定理 | 完整核验内容 | Lean 入口 |
|---|---|---|
| 1 | 分位点存在；第二阶阈值位置；任意两个不同固定分位点的窗口宽度为 Θ(r) | `Vale.windowTheorem1` |
| 2 | 最坏成功概率严格为正；失败概率上界、带 m≤r 条件的下界；负对数成功概率上界及 R≥1 时的匹配下界 | `Vale.windowTheorem2` |
| 3 | 覆盖 E 的任意真实有序仿射帽，固定的测试族必命中；终端和每个有效尺度有统一常数个测试，具有原文质量下界 | `Vale.windowTheorem3` |

`Vale.sharpTransitionWindow` 是三条目标命题的合取。完整陈述见 [WindowTargets.lean](Vale/WindowTargets.lean)，证明见 [WindowResults.lean](Vale/WindowResults.lean) 与 [WindowMain.lean](Vale/WindowMain.lean)。

重要语义：非空 E 的最小受限 Helly 数；任意有限维实仿射空间经原点/仿射包转化，不额外要求环境维数、闭性、一般位置。按标签计数，允许重复位置。颜色是真正独立均匀的全部 r^n 个词；总删除预算只有一个，且每次删除后允许不同公共交点。最坏成功率取所有标号配置的最小值。常数的作用域与原文一致。Lean 中 log 0 是总化定义，因此定理 2 额外显式证明 p>0，防止虚假通过。

核验关键：固定 Lean 4.34.1、固定 mathlib；72 条声明公理报告只含 `propext`、`Classical.choice`、`Quot.sound`。实际主证明无 `sorry`、`admit` 或额外公理。独立挑战允许三个题面占位符，不进入解答依赖。数值对照与一般证明严格区分。

旧的部分核验记录保留在 audit 下，历史的 45 个 Comparator 声明不是三条完整主定理的记录。复跑请使用 [README](README.md) 和新的严格 Comparator 题面。本页仅记录 v0.5.0 的固定容忍度核验。后续[补充证明](extension/README.md)已覆盖伴随论文的七项精确目标命题和附录 A 的更强产品定理。形式化不等于首创性判定或期刊同行评审。
