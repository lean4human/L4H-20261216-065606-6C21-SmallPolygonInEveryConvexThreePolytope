import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt778 (d : ℕ) := Fin d → ℝ

noncomputable def dim778 {d : ℕ} (S : Finset (Pt778 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt778 d)))

def supporting778 {d : ℕ} (S T : Finset (Pt778 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt778 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) :
    Finset (Finset (Pt778 d)) := by
  classical
  exact S.powerset.filter fun T => supporting778 S T ∧ dim778 T = k

noncomputable def f778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) : ℕ :=
  (faces778 S k).card

def wishpool_target_prop : Prop :=
  ∀ S : Finset (Pt778 3), dim778 S = 3 →
    ∃ T ∈ faces778 S 2, 3 ≤ f778 T 0 ∧ f778 T 0 ≤ 5