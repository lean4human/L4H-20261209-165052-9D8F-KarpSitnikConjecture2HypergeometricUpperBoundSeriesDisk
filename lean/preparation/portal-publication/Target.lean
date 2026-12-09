import Mathlib

open scoped BigOperators
open Polynomial

noncomputable def KarpSitnikLukeUpper.pochRatio {q : ℕ}
    (a b : Fin q → ℝ) (n : ℕ) : ℝ :=
  (∏ i, (ascPochhammer ℝ n).eval (a i)) /
    ∏ i, (ascPochhammer ℝ n).eval (b i)

noncomputable def KarpSitnikLukeUpper.term {q : ℕ}
    (σ : ℝ) (a b : Fin q → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval σ * KarpSitnikLukeUpper.pochRatio a b n /
    (n.factorial : ℝ) * z ^ n

noncomputable def KarpSitnikLukeUpper.hyper {q : ℕ}
    (σ : ℝ) (a b : Fin q → ℝ) (z : ℝ) : ℝ :=
  ∑' n, KarpSitnikLukeUpper.term σ a b z n

noncomputable def KarpSitnikLukeUpper.gammaProduct {q : ℕ}
    (σ : ℝ) (a b : Fin q → ℝ) : ℝ :=
  ∏ i, Real.Gamma (a i) * Real.Gamma (b i - σ) /
    (Real.Gamma (b i) * Real.Gamma (a i - σ))

/-- The asymptotically motivated form of Conjecture 2 inside the series disk. -/
def wishpool_target_prop : Prop :=
  ∀ (q : ℕ) (a b : Fin q → ℝ) (σ x : ℝ),
    (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 < ∑ i, (b i - a i) →
    0 < σ → (∀ i, σ ≤ a i) → 0 < x → x < 1 →
    Summable (KarpSitnikLukeUpper.term σ a b (-x)) →
    0 < KarpSitnikLukeUpper.gammaProduct σ a b →
    KarpSitnikLukeUpper.hyper σ a b (-x) <
      1 / (1 + x * (KarpSitnikLukeUpper.gammaProduct σ a b) ^ (1 / σ)) ^ σ
