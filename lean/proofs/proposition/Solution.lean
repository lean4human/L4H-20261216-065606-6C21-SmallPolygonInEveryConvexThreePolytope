import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

open Finset

/-- Every segment in the set can be extended a little at its first point. -/
def m778_RelOpen {d : ℕ} (C : Set (Pt778 d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ e : ℝ, 0 < e ∧ x + e • (x - y) ∈ C

theorem m778_shrink {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) {z v : Pt778 d} {e t : ℝ}
    (hz : z ∈ C) (hv : z + e • v ∈ C) (ht : 0 ≤ t) (hte : t ≤ e) : z + t • v ∈ C := by
  rcases eq_or_lt_of_le (ht.trans hte) with h | h
  · have : t = 0 := by linarith
    simpa [this] using hz
  · have h1 : 0 ≤ t / e := by positivity
    have h2 : t / e ≤ 1 := (div_le_one h).2 hte
    have h3 := hC hz hv (sub_nonneg.2 h2) h1 (by ring)
    convert h3 using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ h.ne']

/-- A relatively open convex set absorbs its directions at each of its points. -/
theorem m778_absorb {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) (ho : m778_RelOpen C) {z : Pt778 d}
    (hz : z ∈ C) {v : Pt778 d} (hv : v ∈ vectorSpan ℝ C) :
    ∃ e : ℝ, 0 < e ∧ z + e • v ∈ C ∧ z + e • (-v) ∈ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨e, he, h⟩ := ho z hz y hy
    refine ⟨min e 1, lt_min he one_pos, ?_, ?_⟩
    · refine m778_shrink hC (e := 1) hz ?_ (le_min he.le zero_le_one) (min_le_right _ _)
      simpa using hy
    · refine m778_shrink hC (e := e) hz ?_ (le_min he.le zero_le_one) (min_le_left _ _)
      simpa using h
  | zero => exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
  | add u v _ _ hu hv =>
    obtain ⟨e, he, h1, h2⟩ := hu
    obtain ⟨e', he', h3, h4⟩ := hv
    have hm : 0 < min e e' := lt_min he he'
    have key : ∀ a b : Pt778 d, z + e • a ∈ C → z + e' • b ∈ C →
        z + (min e e' / 2) • (a + b) ∈ C := by
      intro a b ha hb
      have h5 := hC (m778_shrink hC hz ha hm.le (min_le_left _ _))
        (m778_shrink hC hz hb hm.le (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h5 using 1
      module
    refine ⟨min e e' / 2, by positivity, key u v h1 h3, ?_⟩
    rw [neg_add]
    exact key _ _ h2 h4
  | smul a v _ hv =>
    obtain ⟨e, he, h1, h2⟩ := hv
    rcases lt_trichotomy a 0 with h | h | h
    · refine ⟨e / (-a), div_pos he (neg_pos.2 h), ?_, ?_⟩
      · convert h2 using 2
        rw [smul_smul, smul_neg, ← neg_smul]
        congr 1
        have : a ≠ 0 := h.ne
        rw [div_neg, neg_mul, div_mul_cancel₀ _ this]
      · convert h1 using 2
        rw [← neg_smul, smul_smul]
        congr 1
        exact div_mul_cancel₀ _ (neg_ne_zero.2 h.ne)
    · subst h
      exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
    · refine ⟨e / a, div_pos he h, ?_, ?_⟩
      · convert h1 using 2
        rw [smul_smul, div_mul_cancel₀ _ h.ne']
      · convert h2 using 2
        rw [← smul_neg, smul_smul, div_mul_cancel₀ _ h.ne']

/-- The points with a given coordinate. -/
def m778_slice {d : ℕ} (C : Set (Pt778 d)) (m : Fin d) (c : ℝ) : Set (Pt778 d) := {x | x ∈ C ∧ x m = c}

/-- Bounded convex sets that are compact or relatively open. -/
structure m778_Good {d : ℕ} (b : Bool) (C : Set (Pt778 d)) : Prop where
  convex : Convex ℝ C
  bounded : ∃ R : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ R
  compact : b = true → IsCompact C
  relopen : b = false → m778_RelOpen C

theorem m778_slice_good {d : ℕ} {b : Bool} {C : Set (Pt778 d)} (h : m778_Good b C) (m : Fin d) (c : ℝ) :
    m778_Good b (m778_slice C m c) where
  convex := by
    intro x hx y hy s t hs ht hst
    refine ⟨h.convex hx.1 hy.1 hs ht hst, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, ← add_mul, hst, one_mul]
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun x hx => hR x hx.1⟩
  compact := fun hb =>
    (h.compact hb).inter_right (isClosed_eq (continuous_apply m) continuous_const)
  relopen := by
    intro hb x hx y hy
    obtain ⟨e, he, h1⟩ := h.relopen hb x hx.1 y hy.1
    refine ⟨e, he, h1, ?_⟩
    simp [hx.2, hy.2]

open Classical in
/-- The Euler characteristic of a set of one of the two kinds. -/
noncomputable def m778_chi {d : ℕ} (b : Bool) (C : Set (Pt778 d)) : ℤ :=
  if C = ∅ then 0 else if b = true then 1 else (-1) ^ Module.finrank ℝ (vectorSpan ℝ C)

theorem m778_chi_empty {d : ℕ} (b : Bool) : m778_chi b (∅ : Set (Pt778 d)) = 0 := by simp [m778_chi]

theorem m778_chi_true {d : ℕ} {C : Set (Pt778 d)} (h : C.Nonempty) : m778_chi true C = 1 := by
  simp [m778_chi, h.ne_empty]

theorem m778_chi_false {d : ℕ} {C : Set (Pt778 d)} (h : C.Nonempty) :
    m778_chi false C = (-1) ^ Module.finrank ℝ (vectorSpan ℝ C) := by
  simp [m778_chi, h.ne_empty]

/-- A slice in a direction that varies loses one dimension. -/
theorem m778_slice_dim {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) (ho : m778_RelOpen C) {m : Fin d}
    {x y : Pt778 d} (hx : x ∈ C) (hy : y ∈ C) (hxy : x m ≠ y m) {c : ℝ}
    (hs : (m778_slice C m c).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ C) = Module.finrank ℝ (vectorSpan ℝ (m778_slice C m c)) + 1 := by
  obtain ⟨z, hz⟩ := hs
  set W := vectorSpan ℝ C with hW
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj m : Pt778 d →ₗ[ℝ] ℝ).domRestrict W
  have hφ : LinearMap.range φ = ⊤ := by
    have h1 : y - x ∈ W := vsub_mem_vectorSpan ℝ hy hx
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / (y m - x m)) • ⟨y - x, h1⟩, ?_⟩
    have h2 : y m - x m ≠ 0 := sub_ne_zero.2 hxy.symm
    simp [φ, LinearMap.domRestrict_apply, div_mul_cancel₀ _ h2]
  have hker : vectorSpan ℝ (m778_slice C m c) = (LinearMap.ker φ).map W.subtype := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      refine Submodule.mem_map.2 ⟨⟨p - q, vsub_mem_vectorSpan ℝ hp.1 hq.1⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [φ, LinearMap.domRestrict_apply, hp.2, hq.2]
    · rintro v hv
      obtain ⟨⟨v, hvW⟩, hv0, rfl⟩ := Submodule.mem_map.1 hv
      rw [LinearMap.mem_ker] at hv0
      have hv0 : v m = 0 := by simpa [φ, LinearMap.domRestrict_apply] using hv0
      obtain ⟨e, he, h1, -⟩ := m778_absorb hC ho hz.1 hvW
      have h2 : z + e • v ∈ m778_slice C m c := ⟨h1, by simp [hv0, hz.2]⟩
      have h3 := vsub_mem_vectorSpan ℝ h2 hz
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      have h4 := Submodule.smul_mem _ e⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at h4
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, finrank_top, Module.finrank_self] at h1
  rw [hker, Submodule.finrank_map_subtype_eq]
  omega

theorem m778_between {d : ℕ} {C : Set (Pt778 d)} (hC : Convex ℝ C) {p q : Pt778 d} (hp : p ∈ C)
    (hq : q ∈ C) {m : Fin d} {c : ℝ} (h1 : p m ≤ c) (h2 : c ≤ q m) : (m778_slice C m c).Nonempty := by
  rcases eq_or_lt_of_le h1 with h | h
  · exact ⟨p, hp, h⟩
  · have h3 : 0 < q m - p m := by linarith
    refine ⟨((q m - c) / (q m - p m)) • p + ((c - p m) / (q m - p m)) • q,
      hC hp hq (div_nonneg (by linarith) h3.le) (div_nonneg (by linarith) h3.le) ?_, ?_⟩
    · field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The characteristic of a set is the sum of the jumps of the characteristics of its slices. -/
theorem m778_jumps {d : ℕ} {b : Bool} {C : Set (Pt778 d)} (h : m778_Good b C) (m : Fin d) :
    ∃ X₀ : Finset ℝ, ∀ X : Finset ℝ, X₀ ⊆ X → ∀ e : ℝ, 0 < e →
      (∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y) →
      ∑ c ∈ X, (m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e))) = m778_chi b C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun X _ e _ _ => ?_⟩
    have : ∀ c, m778_slice (∅ : Set (Pt778 d)) m c = ∅ := fun c => by ext x; simp [m778_slice]
    simp [this, m778_chi_empty]
  -- it suffices to find one jump
  have jump : ∀ (a : ℝ) (X : Finset ℝ) (e : ℝ), a ∈ X →
      (∀ c ∈ X, m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e)) = if c = a then m778_chi b C else 0) →
      ∑ c ∈ X, (m778_chi b (m778_slice C m c) - m778_chi b (m778_slice C m (c + e))) = m778_chi b C := by
    intro a X e ha hX
    rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq' X a, ite_eq_left ha]
  have hempty : ∀ c, ¬ (m778_slice C m c).Nonempty → m778_chi b (m778_slice C m c) = 0 := by
    intro c hc
    rw [Set.not_nonempty_iff_eq_empty.1 hc, m778_chi_empty]
  cases b with
  | true =>
    have hcomp := h.compact rfl
    obtain ⟨p, hp, hpm⟩ := hcomp.exists_isMinOn hne (continuous_apply m).continuousOn
    obtain ⟨q, hq, hqm⟩ := hcomp.exists_isMaxOn hne (continuous_apply m).continuousOn
    have hiff : ∀ c, (m778_slice C m c).Nonempty ↔ p m ≤ c ∧ c ≤ q m := by
      intro c
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hpm hz, hqm hz⟩
      · rintro ⟨h1, h2⟩
        exact m778_between h.convex hp hq h1 h2
    have hv : ∀ c, m778_chi true (m778_slice C m c) = if p m ≤ c ∧ c ≤ q m then 1 else 0 := by
      intro c
      split_ifs with hc
      · exact m778_chi_true ((hiff c).2 hc)
      · exact hempty c fun h' => hc ((hiff c).1 h')
    refine ⟨{p m, q m}, fun X hX e he hgap => jump (q m) X e (hX (by simp)) fun c hc => ?_⟩
    have hpX : p m ∈ X := hX (by simp)
    have hqX : q m ∈ X := hX (by simp)
    have hpq : p m ≤ q m := hpm hq
    rw [hv, hv, m778_chi_true hne]
    rcases lt_trichotomy c (q m) with h1 | h1 | h1
    · have h2 := hgap c hc _ hqX h1
      rw [ite_eq_right (c := c = q m) h1.ne]
      rcases lt_or_ge c (p m) with h3 | h3
      · have h4 := hgap c hc _ hpX h3
        rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · rw [ite_eq_left ⟨h3, h1.le⟩, ite_eq_left ⟨by linarith, h2.le⟩]
        rfl
    · subst h1
      rw [ite_eq_left ⟨hpq, le_rfl⟩, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (c := c = q m) h1.ne', ite_eq_right (by rintro ⟨-, h⟩; linarith),
        ite_eq_right (by rintro ⟨-, h⟩; linarith)]
      rfl
  | false =>
    have ho := h.relopen rfl
    by_cases hconst : ∀ x ∈ C, ∀ y ∈ C, x m = y m
    · obtain ⟨p, hp⟩ := hne
      have hs : m778_slice C m (p m) = C := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hconst x hx p hp⟩⟩
      have hs' : ∀ c, c ≠ p m → m778_chi false (m778_slice C m c) = 0 := by
        intro c hc
        refine hempty c ?_
        rintro ⟨x, hx, rfl⟩
        exact hc (hconst x hx p hp)
      refine ⟨{p m}, fun X hX e he hgap => jump (p m) X e (hX (by simp)) fun c hc => ?_⟩
      have hpX : p m ∈ X := hX (by simp)
      have h1 : c + e ≠ p m := by
        rcases lt_trichotomy c (p m) with h1 | h1 | h1
        · exact (hgap c hc _ hpX h1).ne
        · intro h; linarith
        · intro h; linarith
      rw [hs' _ h1, sub_zero]
      split_ifs with h2
      · rw [h2, hs]
      · exact hs' c h2
    · push Not at hconst
      obtain ⟨x, hx, y, hy, hxy⟩ := hconst
      obtain ⟨R, hR⟩ := h.bounded
      set I : Set ℝ := (fun z : Pt778 d => z m) '' C with hI
      have hIne : I.Nonempty := hne.image _
      have hIb : BddBelow I := ⟨-R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).1⟩
      have hIa : BddAbove I := ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).2⟩
      have hiff : ∀ c, (m778_slice C m c).Nonempty ↔ sInf I < c ∧ c < sSup I := by
        intro c
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ : ∃ w ∈ C, w m ≠ z m := by
            by_cases h1 : x m = z m
            · exact ⟨y, hy, fun h2 => hxy (h1.trans h2.symm)⟩
            · exact ⟨x, hx, h1⟩
          obtain ⟨e, he, h1, h2⟩ := m778_absorb h.convex ho hz (vsub_mem_vectorSpan ℝ hw hz)
          have h3 := csInf_le hIb ⟨_, h1, rfl⟩
          have h4 := csInf_le hIb ⟨_, h2, rfl⟩
          have h5 := le_csSup hIa ⟨_, h1, rfl⟩
          have h6 := le_csSup hIa ⟨_, h2, rfl⟩
          simp only [vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
            smul_eq_mul] at h3 h4 h5 h6
          rcases lt_or_gt_of_ne hwz with h7 | h7
          · have h8 : 0 < e * (z m - w m) := mul_pos he (by linarith)
            constructor <;> nlinarith
          · have h8 : 0 < e * (w m - z m) := mul_pos he (by linarith)
            constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hIne h1
          obtain ⟨_, ⟨q, hq, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hIne h2
          exact m778_between h.convex hp hq h3.le h4.le
      have hv : ∀ c, m778_chi false (m778_slice C m c) =
          if sInf I < c ∧ c < sSup I then -m778_chi false C else 0 := by
        intro c
        split_ifs with hc
        · have h1 := (hiff c).2 hc
          rw [m778_chi_false h1, m778_chi_false hne, m778_slice_dim h.convex ho hx hy hxy h1, pow_succ]
          ring
        · exact hempty c fun h' => hc ((hiff c).1 h')
      have hlt : sInf I < sSup I := by
        have := (hiff (x m)).1 ⟨x, hx, rfl⟩
        exact this.1.trans this.2
      refine ⟨{sInf I, sSup I}, fun X hX e he hgap => jump (sInf I) X e (hX (by simp))
        fun c hc => ?_⟩
      have hpX : sInf I ∈ X := hX (by simp)
      have hqX : sSup I ∈ X := hX (by simp)
      rw [hv, hv]
      rcases lt_trichotomy c (sInf I) with h1 | h1 | h1
      · have h2 := hgap c hc _ hpX h1
        rw [ite_eq_right (c := c = sInf I) h1.ne, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · have h2 := hgap c hc _ hqX (h1 ▸ hlt)
        rw [ite_eq_left (c := c = sInf I) h1, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_left ⟨by linarith, h2⟩]
        ring
      · rw [ite_eq_right (c := c = sInf I) h1.ne']
        rcases lt_or_ge c (sSup I) with h3 | h3
        · have h2 := hgap c hc _ hqX h3
          rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨by linarith, h2⟩, sub_self]
        · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith)]
          rfl

theorem m778_exists_gap (X : Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y := by
  classical
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 < p.2) →
      ∃ e : ℝ, 0 < e ∧ ∀ p ∈ P, p.1 + e < p.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert q P _ ih =>
      intro hP
      obtain ⟨e, he, h⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hq := hP q (Finset.mem_insert_self _ _)
      refine ⟨min e ((q.2 - q.1) / 2), lt_min he (by linarith), fun p hp => ?_⟩
      have h1 := min_le_left e ((q.2 - q.1) / 2)
      have h2 := min_le_right e ((q.2 - q.1) / 2)
      rcases Finset.mem_insert.1 hp with rfl | hp
      · linarith
      · linarith [h p hp]
  obtain ⟨e, he, h⟩ := key ((X ×ˢ X).filter fun p => p.1 < p.2) (by simp)
  exact ⟨e, he, fun x hx y hy hxy => h (x, y) (by simp [hx, hy, hxy])⟩

open Classical in
/-- A linear relation between indicators gives the same relation between characteristics. -/
theorem m778_chi_relation {d : ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → Bool) (m : ℕ) :
    ∀ C : ι → Set (Pt778 d), (∀ i, m778_Good (b i) (C i)) →
      (∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, ∀ k : Fin d, m ≤ k.val → x k = y k) →
      (∀ x, ∑ i, (if x ∈ C i then e i else 0) = 0) → ∑ i, e i * m778_chi (b i) (C i) = 0 := by
  induction m with
  | zero =>
    intro C _ hagree hsum
    by_cases hne : ∃ i, (C i).Nonempty
    · obtain ⟨i₀, p, hp⟩ := hne
      rw [← hsum p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (C i).eq_empty_or_nonempty with h | h
      · rw [h, m778_chi_empty]
        simp
      · have h1 : C i = {p} := by
          obtain ⟨q, hq⟩ := h
          ext x
          constructor
          · intro hx
            exact funext fun k => hagree i i₀ x hx p hp k (Nat.zero_le _)
          · rintro rfl
            have : x = q := funext fun k => hagree i₀ i x hp q hq k (Nat.zero_le _)
            exact this ▸ hq
        rw [h1]
        have h2 : m778_chi (b i) ({p} : Set (Pt778 d)) = 1 := by
          cases b i with
          | true => exact m778_chi_true (Set.singleton_nonempty p)
          | false => rw [m778_chi_false (Set.singleton_nonempty p), vectorSpan_singleton, finrank_bot,
              pow_zero]
        simp [h2]
    · push Not at hne
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hne i, m778_chi_empty, mul_zero]
  | succ m ih =>
    intro C hgood hagree hsum
    by_cases hm : m < d
    · have hzero : ∀ c, ∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) = 0 := by
        intro c
        refine ih (fun i => m778_slice (C i) ⟨m, hm⟩ c) (fun i => m778_slice_good (hgood i) _ c) ?_ ?_
        · intro i j x hx y hy k hk
          rcases eq_or_lt_of_le hk with h | h
          · have : k = ⟨m, hm⟩ := Fin.ext h.symm
            rw [this, hx.2, hy.2]
          · exact hagree i j x hx.1 y hy.1 k h
        · intro x
          by_cases hx : x ⟨m, hm⟩ = c
          · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum x)
            simp [m778_slice, hx]
          · simp [m778_slice, hx]
      choose X₀ hX₀ using fun i => m778_jumps (hgood i) ⟨m, hm⟩
      obtain ⟨δ, hδ, hgap⟩ := m778_exists_gap (Finset.univ.biUnion X₀)
      have h1 : ∀ i, m778_chi (b i) (C i) = ∑ c ∈ Finset.univ.biUnion X₀,
          (m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) - m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ (c + δ))) :=
        fun i => (hX₀ i _ (Finset.subset_biUnion_of_mem X₀ (Finset.mem_univ i)) δ hδ hgap).symm
      calc ∑ i, e i * m778_chi (b i) (C i)
          = ∑ c ∈ Finset.univ.biUnion X₀,
            (∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ c) -
              ∑ i, e i * m778_chi (b i) (m778_slice (C i) ⟨m, hm⟩ (c + δ))) := by
            simp only [← Finset.sum_sub_distrib, ← mul_sub]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [h1 i, Finset.mul_sum]
        _ = 0 := by simp [hzero]
    · exact ih C hgood (fun i j x hx y hy k hk => absurd k.isLt (by omega)) hsum

/-- Nonnegative weights on `T` with sum one that represent `x`. -/
def m778_Rep {d : ℕ} (T : Finset (Pt778 d)) (x : Pt778 d) (w : Pt778 d → ℝ) : Prop :=
  (∀ t ∈ T, 0 ≤ w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x

/-- The relative interior of the convex hull: all weights are positive. -/
def m778_ri {d : ℕ} (T : Finset (Pt778 d)) : Set (Pt778 d) :=
  {x | ∃ w : Pt778 d → ℝ, (∀ t ∈ T, 0 < w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x}

theorem m778_mem_hull_iff {d : ℕ} {T : Finset (Pt778 d)} {x : Pt778 d} :
    x ∈ convexHull ℝ (T : Set (Pt778 d)) ↔ ∃ w, m778_Rep T x w := by
  rw [Finset.mem_convexHull']
  rfl

theorem m778_rep_mix {d : ℕ} {T : Finset (Pt778 d)} {x y : Pt778 d} {v w : Pt778 d → ℝ}
    (hv : m778_Rep T x v) (hw : m778_Rep T y w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    m778_Rep T (a • x + b • y) (fun t => a * v t + b * w t) := by
  refine ⟨fun t ht => add_nonneg (mul_nonneg ha (hv.1 t ht)) (mul_nonneg hb (hw.1 t ht)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.2.1, hw.2.1, mul_one, mul_one,
      hab]
  · rw [← hv.2.2, ← hw.2.2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [add_smul, smul_smul, smul_smul]

theorem m778_ri_mix {d : ℕ} {T : Finset (Pt778 d)} {x y : Pt778 d} (hx : x ∈ m778_ri T)
    (hy : y ∈ convexHull ℝ (T : Set (Pt778 d))) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • x + b • y ∈ m778_ri T := by
  obtain ⟨v, hv, hv1, hvx⟩ := hx
  obtain ⟨w, hw⟩ := m778_mem_hull_iff.1 hy
  have h := m778_rep_mix (v := v) ⟨fun t ht => (hv t ht).le, hv1, hvx⟩ hw ha.le hb hab
  exact ⟨_, fun t ht => add_pos_of_pos_of_nonneg (mul_pos ha (hv t ht))
    (mul_nonneg hb (hw.1 t ht)), h.2⟩

theorem m778_ri_subset {d : ℕ} (T : Finset (Pt778 d)) : m778_ri T ⊆ convexHull ℝ (T : Set (Pt778 d)) := by
  rintro x ⟨w, hw, h⟩
  exact m778_mem_hull_iff.2 ⟨w, fun t ht => (hw t ht).le, h⟩

theorem m778_ri_nonempty {d : ℕ} {T : Finset (Pt778 d)} (h : T.Nonempty) : (m778_ri T).Nonempty := by
  have h1 : (0 : ℝ) < T.card := by exact_mod_cast h.card_pos
  refine ⟨_, fun _ => (T.card : ℝ)⁻¹, fun _ _ => inv_pos.2 h1, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1.ne']

theorem m778_ri_relopen {d : ℕ} (T : Finset (Pt778 d)) : m778_RelOpen (m778_ri T) := by
  rintro x ⟨v, hv, hv1, rfl⟩ y ⟨w, hw, hw1, rfl⟩
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h] at hv1
    · exact h
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image v hne
  have h0 := hv t₀ ht₀
  refine ⟨v t₀, h0, fun t => v t + v t₀ * (v t - w t), fun t ht => ?_, ?_, ?_⟩
  · have h1 : w t ≤ 1 := hw1 ▸ Finset.single_le_sum (fun s hs => (hw s hs).le) ht
    have h2 := hmin t ht
    have h3 := mul_pos h0 (hv t ht)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv1, hw1]
    ring
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    module

theorem m778_hull_bounded {d : ℕ} (T : Finset (Pt778 d)) :
    ∃ R : ℝ, ∀ x ∈ convexHull ℝ (T : Set (Pt778 d)), ∀ i, |x i| ≤ R := by
  have h := isBounded_convexHull.2 (T.finite_toSet.isBounded)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
  exact ⟨R, fun x hx i => (norm_le_pi_norm x i).trans (hR x hx)⟩

theorem m778_ri_good {d : ℕ} (T : Finset (Pt778 d)) : m778_Good false (m778_ri T) where
  convex := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    · exact m778_ri_mix hx (m778_ri_subset T hy) h hb hab
  bounded := by
    obtain ⟨R, hR⟩ := m778_hull_bounded T
    exact ⟨R, fun x hx => hR x (m778_ri_subset T hx)⟩
  compact := by simp
  relopen := fun _ => m778_ri_relopen T

theorem m778_hull_good {d : ℕ} (T : Finset (Pt778 d)) :
    m778_Good true (convexHull ℝ (T : Set (Pt778 d))) where
  convex := convex_convexHull ℝ _
  bounded := m778_hull_bounded T
  compact := fun _ => T.finite_toSet.isCompact_convexHull ℝ
  relopen := by simp

theorem m778_span_ri {d : ℕ} (T : Finset (Pt778 d)) :
    vectorSpan ℝ (m778_ri T) = vectorSpan ℝ (T : Set (Pt778 d)) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ (m778_ri_subset T hp))
      (convexHull_subset_affineSpan _ (m778_ri_subset T hq))
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨s, hs, t, ht, rfl⟩
    obtain ⟨c, hc⟩ := m778_ri_nonempty ⟨s, hs⟩
    have key : ∀ u ∈ T, (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • u ∈ m778_ri T := fun u hu =>
      m778_ri_mix hc (subset_convexHull ℝ _ hu) (by norm_num) (by norm_num) (by norm_num)
    have h := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ (key s hs) (key t ht))
    have e : s - t = (2 : ℝ) • (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • s) -
        ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • t)) := by module
    change s - t ∈ vectorSpan ℝ (m778_ri T)
    rw [e]
    exact h

/-- Every point of the hull is in the relative interior of a face. -/
theorem m778_exists_face {d : ℕ} {S : Finset (Pt778 d)} {x : Pt778 d}
    (hx : x ∈ convexHull ℝ (S : Set (Pt778 d))) : ∃ T, T ⊆ S ∧ supporting778 S T ∧ x ∈ m778_ri T := by
  classical
  obtain ⟨w₀, hw₀⟩ := m778_mem_hull_iff.1 hx
  set T := S.filter fun t => ∃ w, m778_Rep S x w ∧ 0 < w t with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hzero : ∀ w, m778_Rep S x w → ∀ t ∈ S, t ∉ T → w t = 0 := by
    intro w hw t ht htT
    by_contra h
    exact htT (Finset.mem_filter.2 ⟨ht, w, hw, lt_of_le_of_ne (hw.1 t ht) (Ne.symm h)⟩)
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∑ t ∈ S, w₀ t = 0 := Finset.sum_eq_zero fun t ht => hzero w₀ hw₀ t ht (by simp [h])
    rw [hw₀.2.1] at h1
    exact one_ne_zero h1
  -- one representation that uses all of `T`
  have hall : ∀ U : Finset (Pt778 d), U ⊆ T → ∃ w, m778_Rep S x w ∧ ∀ t ∈ U, 0 < w t := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨w₀, hw₀, by simp⟩
    | insert s U _ ih =>
      intro hU
      obtain ⟨v, hv, hvU⟩ := ih fun t ht => hU (Finset.mem_insert_of_mem ht)
      obtain ⟨-, w, hw, hws⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self s U))
      have h3 := m778_rep_mix hv hw (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x by module] at h3
      refine ⟨_, h3, ?_⟩
      intro t ht
      have h1 := hv.1 t (hTS (hU ht))
      have h2 := hw.1 t (hTS (hU ht))
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have := hws; positivity
      · have := hvU t ht; positivity
  obtain ⟨w, hw, hwT⟩ := hall T subset_rfl
  have hxT : x ∈ m778_ri T := by
    refine ⟨w, hwT, ?_, ?_⟩
    · rw [← hw.2.1]
      exact Finset.sum_subset hTS fun t ht htT => hzero w hw t ht htT
    · rw [← hw.2.2]
      refine Finset.sum_subset hTS fun t ht htT => ?_
      rw [hzero w hw t ht htT, zero_smul]
  refine ⟨T, hTS, ⟨hne, ?_⟩, hxT⟩
  set V := vectorSpan ℝ (m778_ri T) with hV
  have hTV : ∀ t ∈ T, t - x ∈ V := by
    intro t ht
    have h1 := m778_ri_mix hxT (subset_convexHull ℝ _ ht) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ h1 hxT)
    convert h2 using 1
    simp only [vsub_eq_sub]
    module
  let A : Set (Pt778 d) := convexHull ℝ ((S \ T : Finset (Pt778 d)) : Set (Pt778 d))
  let B : Set (Pt778 d) := {z | z - x ∈ V}
  have hA : IsCompact A := (S \ T).finite_toSet.isCompact_convexHull ℝ
  have hBc : Convex ℝ B := by
    intro y hy z hz a b _ _ hab
    have h1 := V.add_mem (V.smul_mem a hy) (V.smul_mem b hz)
    change a • y + b • z - x ∈ V
    convert h1 using 1
    rw [show a = 1 - b by linarith]
    module
  have hBcl : IsClosed B :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    obtain ⟨c, hc0, hc1, hcy⟩ := m778_mem_hull_iff.1 hyA
    obtain ⟨e, he, -, h2⟩ := m778_absorb (m778_ri_good T).convex (m778_ri_relopen T) hxT hyB
    obtain ⟨v, hv0, hv1, hvx⟩ := h2
    -- extend both by zero to `S`
    have hc' : m778_Rep S y (fun t => if t ∈ T then 0 else c t) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact hc0 t (Finset.mem_sdiff.2 ⟨ht, h⟩)
      · rw [← hc1, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_right (Finset.mem_sdiff.1 ht).2
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
      · rw [← hcy, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_right (Finset.mem_sdiff.1 ht).2]
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
    have hv' : m778_Rep S (x + e • (-(y - x))) (fun t => if t ∈ T then v t else 0) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact (hv0 t h).le
        · exact le_rfl
      · rw [← hv1, ← Finset.sum_subset hTS]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_left ht
        · intro t _ h
          simp [h]
      · rw [← hvx, ← Finset.sum_subset hTS]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_left ht]
        · intro t _ h
          simp [h]
    have h1e : 0 < 1 + e := by linarith
    have hmix := m778_rep_mix hv' hc' (a := 1 / (1 + e)) (b := e / (1 + e)) (by positivity)
      (by positivity) (by field_simp)
    have hxx : (1 / (1 + e)) • (x + e • (-(y - x))) + (e / (1 + e)) • y = x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [hxx] at hmix
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ S \ T, 0 < c t := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hc1] at this
      linarith
    have h3 := hzero _ hmix t (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2
    simp only [(Finset.mem_sdiff.1 ht).2, ite_false, mul_zero, zero_add] at h3
    have h4 : 0 < e / (1 + e) * c t := by positivity
    exact h4.ne' h3
  obtain ⟨L, u, v, hLA, huv, hLB⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) hA hBc hBcl hdisj
  have hLV : ∀ z ∈ V, L z = 0 := by
    intro z hz
    by_contra h
    have h1 := hLB (x + ((v - L x) / L z) • z) (by
      change x + ((v - L x) / L z) • z - x ∈ V
      rw [add_sub_cancel_left]
      exact V.smul_mem _ hz)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
    linarith
  have hLT : ∀ t ∈ T, L t = L x := by
    intro t ht
    have := hLV _ (hTV t ht)
    rw [map_sub] at this
    linarith
  have hLS : ∀ t ∈ S, t ∉ T → L t < L x := by
    intro t ht htT
    have h1 := hLA t (subset_convexHull ℝ _ (by simp [ht, htT]))
    have h2 := hLB x (by change x - x ∈ V; rw [sub_self]; exact V.zero_mem)
    linarith
  refine ⟨L.toLinearMap, L x, fun t ht => ?_, fun t ht => ⟨fun h => hLT t h, fun h => ?_⟩⟩
  · by_cases h : t ∈ T
    · exact (hLT t h).le
    · exact (hLS t ht h).le
  · by_contra h'
    exact (hLS t ht h').ne h

theorem m778_face_subset_of_mem {d : ℕ} {S T U : Finset (Pt778 d)} (hT : supporting778 S T) (hTS : T ⊆ S)
    (hUS : U ⊆ S) {x : Pt778 d} (hxT : x ∈ m778_ri T) (hxU : x ∈ m778_ri U) : U ⊆ T := by
  obtain ⟨-, L, a, hL, hLT⟩ := hT
  obtain ⟨v, -, hv1, hvx⟩ := hxT
  obtain ⟨w, hw, hw1, hwx⟩ := hxU
  have h1 : L x = a := by
    rw [← hvx, map_sum]
    calc ∑ t ∈ T, L (v t • t) = ∑ t ∈ T, v t * a := Finset.sum_congr rfl fun t ht => by
          rw [map_smul, smul_eq_mul, (hLT t (hTS ht)).1 ht]
      _ = a := by rw [← Finset.sum_mul, hv1, one_mul]
  have h2 : ∑ t ∈ U, w t * (a - L t) = 0 := by
    have h3 : ∑ t ∈ U, w t * L t = a := by
      rw [← h1, ← hwx, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, h3, one_mul, sub_self]
  intro t ht
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hw t ht).le (sub_nonneg.2 (hL t (hUS ht)))).1 h2 t ht
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (hw t ht).ne'
  · exact (hLT t (hUS ht)).2 (by linarith)

open Classical in
/-- Euler's relation for all nonempty faces, the whole set included. -/
theorem m778_euler {d : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset.filter (fun T => supporting778 S T), (-1 : ℤ) ^ dim778 T = 1 := by
  set Φ := S.powerset.filter (fun T => supporting778 S T) with hΦ
  have hmem : ∀ T, T ∈ Φ ↔ T ⊆ S ∧ supporting778 S T := by
    intro T
    simp only [hΦ, Finset.mem_filter, Finset.mem_powerset]
  have h := m778_chi_relation (d := d) (ι := Option Φ) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim true fun _ => false) d
    (fun i => i.elim (convexHull ℝ (S : Set (Pt778 d))) fun T => m778_ri T.1)
    (by
      rintro (_ | T)
      · exact m778_hull_good S
      · exact m778_ri_good T.1)
    (fun i j x _ y _ k hk => absurd k.isLt (by omega))
    (by
      intro x
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      by_cases hx : x ∈ convexHull ℝ (S : Set (Pt778 d))
      · obtain ⟨T, hTS, hT, hxT⟩ := m778_exists_face hx
        rw [Finset.sum_eq_single (⟨T, (hmem T).2 ⟨hTS, hT⟩⟩ : Φ)]
        · simp [hx, hxT]
        · rintro ⟨U, hU⟩ - hne
          obtain ⟨hUS, hU⟩ := (hmem U).1 hU
          refine ite_eq_right fun hxU => hne (Subtype.ext ?_)
          exact (m778_face_subset_of_mem hT hTS hUS hxT hxU).antisymm
            (m778_face_subset_of_mem hU hUS hTS hxU hxT)
        · simp
      · refine (congrArg₂ (· + ·) (ite_eq_right hx) (Finset.sum_eq_zero fun T _ =>
          ite_eq_right fun hxT => hx ?_)).trans (add_zero (0 : ℤ))
        exact convexHull_mono (by exact_mod_cast ((hmem T.1).1 T.2).1) (m778_ri_subset _ hxT))
  rw [Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  rw [m778_chi_true (by simpa using hS)] at h
  have h1 : ∀ T : Φ, m778_chi false (m778_ri T.1) = (-1) ^ dim778 T.1 := by
    intro T
    rw [m778_chi_false (m778_ri_nonempty ((hmem T.1).1 T.2).2.1), m778_span_ri]
    rfl
  simp only [h1] at h
  rw [← Finset.sum_coe_sort Φ]
  rw [← Finset.mul_sum] at h
  linarith

theorem m778_mem_faces {d : ℕ} {S T : Finset (Pt778 d)} {k : ℕ} :
    T ∈ faces778 S k ↔ T ⊆ S ∧ supporting778 S T ∧ dim778 T = k := by
  classical
  unfold faces778
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- A face of a face is a face. -/
theorem m778_face_trans {d : ℕ} {S T U : Finset (Pt778 d)} (hUT : U ⊆ T)
    (h1 : supporting778 S T) (h2 : supporting778 T U) : supporting778 S U := by
  classical
  obtain ⟨-, L, a, hL, hLT⟩ := h1
  obtain ⟨hU, M, b, hM, hMU⟩ := h2
  refine ⟨hU, ?_⟩
  -- a common positive step for the finitely many points outside `T`
  have hstep : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, x ∉ T → e * (M x - b) < a - L x := by
    have key : ∀ R : Finset (Pt778 d), (∀ x ∈ R, 0 < a - L x) →
        ∃ e : ℝ, 0 < e ∧ ∀ x ∈ R, e * (M x - b) < a - L x := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert y R _ ih =>
        intro hR
        obtain ⟨e, he, hR'⟩ := ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
        have hy := hR y (Finset.mem_insert_self _ _)
        refine ⟨min e ((a - L y) / (2 * (|M y - b| + 1))), lt_min he (by positivity), ?_⟩
        intro x hx
        have hm1 := min_le_left e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm2 := min_le_right e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm0 : 0 < min e ((a - L y) / (2 * (|M y - b| + 1))) := lt_min he (by positivity)
        set m := min e ((a - L y) / (2 * (|M y - b| + 1)))
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have h1 : m * (M x - b) ≤ m * (|M x - b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M x - b)]) hm0.le
          have h2 : m * (|M x - b| + 1) ≤ (a - L x) / 2 := by
            have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ |M x - b| + 1)
            refine this.trans (le_of_eq ?_)
            field_simp
          linarith
        · have h1 := hR' x hx
          have h3 := hR x (Finset.mem_insert_of_mem hx)
          rcases le_or_gt (M x - b) 0 with h | h
          · nlinarith
          · nlinarith
    obtain ⟨e, he, h⟩ := key (S.filter fun x => x ∉ T) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hL x hx.1
      have h2 : L x ≠ a := fun h => hx.2 ((hLT x hx.1).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith)
    exact ⟨e, he, fun x hx hxT => h x (Finset.mem_filter.2 ⟨hx, hxT⟩)⟩
  obtain ⟨e, he, hstep⟩ := hstep
  refine ⟨L + e • M, a + e * b, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · have := hM x hxT
      have := (hLT x hx).1 hxT
      nlinarith
    · have := hstep x hx hxT
      nlinarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · rw [hMU x hxT, (hLT x hx).1 hxT]
      constructor
      · intro h; rw [h]
      · intro h
        have : e * (M x - b) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h he.ne'
        · linarith
    · have := hstep x hx hxT
      constructor
      · intro h; exact absurd (hUT h) hxT
      · intro h; nlinarith

theorem m778_dim_mono {d : ℕ} {S T : Finset (Pt778 d)} (h : S ⊆ T) : dim778 S ≤ dim778 T := by
  unfold dim778
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.2 h))

theorem m778_dim_empty {d : ℕ} : dim778 (∅ : Finset (Pt778 d)) = 0 := by
  unfold dim778
  rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]

theorem m778_span_eq_of_dim_le {d : ℕ} {T S : Finset (Pt778 d)} (hTS : T ⊆ S)
    (hd : dim778 S ≤ dim778 T) :
    vectorSpan ℝ (T : Set (Pt778 d)) = vectorSpan ℝ (S : Set (Pt778 d)) :=
  Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ (Finset.coe_subset.2 hTS)) hd

/-- A functional with one value on a set vanishes on its directions. -/
theorem m778_vanish {d : ℕ} {T : Finset (Pt778 d)} {L : Pt778 d →ₗ[ℝ] ℝ} {a : ℝ}
    (h : ∀ x ∈ T, L x = a) : ∀ v ∈ vectorSpan ℝ (T : Set (Pt778 d)), L v = 0 := by
  have h1 : vectorSpan ℝ (T : Set (Pt778 d)) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub, h x hx, h y hy, sub_self]
  exact fun v hv => h1 hv

/-- The only face of full dimension is the whole set. -/
theorem m778_face_full {d : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T)
    (hd : dim778 S ≤ dim778 T) : T = S := by
  obtain ⟨⟨t, ht⟩, L, a, -, hLT⟩ := hT
  have h1 := m778_vanish fun x hx => (hLT x (hTS hx)).1 hx
  rw [m778_span_eq_of_dim_le hTS hd] at h1
  refine hTS.antisymm fun s hs => (hLT s hs).2 ?_
  have h2 := h1 _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs) (Finset.mem_coe.2 (hTS ht)))
  rw [vsub_eq_sub, map_sub, (hLT t (hTS ht)).1 ht] at h2
  linarith

theorem m778_self_face {d : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) : supporting778 S S :=
  ⟨hS, 0, 0, by simp, by simp⟩

theorem m778_f_top {d m : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) (hd : dim778 S = m) :
    f778 S m = 1 := by
  have : faces778 S m = {S} := by
    ext T
    rw [m778_mem_faces, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact m778_face_full h1 h2 (by omega)
    · rintro rfl
      exact ⟨subset_rfl, m778_self_face hS, hd⟩
  rw [f778, this, Finset.card_singleton]

/-- Euler's relation in terms of the face numbers. -/
theorem m778_euler_f {d m : ℕ} {S : Finset (Pt778 d)} (hS : S.Nonempty) (hd : dim778 S = m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * f778 S k = 1 := by
  classical
  refine Eq.trans ?_ (m778_euler hS)
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (m + 1)) (g := dim778)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ T ∈ (S.powerset.filter fun T => supporting778 S T).filter
        (fun T => dim778 T = k), (-1 : ℤ) ^ dim778 T = (-1) ^ k := fun T hT => by
      rw [(Finset.mem_filter.1 hT).2]
    have h2 : faces778 S k = (S.powerset.filter fun T => supporting778 S T).filter
        (fun T => dim778 T = k) := by
      ext T
      simp only [m778_mem_faces, Finset.mem_filter, Finset.mem_powerset, and_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm, f778, h2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have := m778_dim_mono hT.1
    rw [Finset.mem_range]
    omega

theorem m778_nonempty_of_dim {d m : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = m + 1) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [m778_dim_empty] at hd
  omega

theorem m778_euler1 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 1) : f778 S 0 = 2 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

theorem m778_euler2 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 2) : f778 S 0 = f778 S 1 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

theorem m778_euler3 {d : ℕ} {S : Finset (Pt778 d)} (hd : dim778 S = 3) :
    f778 S 0 + f778 S 2 = f778 S 1 + 2 := by
  have hS := m778_nonempty_of_dim hd
  have h := m778_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m778_f_top hS hd] at h
  push_cast at h
  omega

/-- The faces of a face are the faces inside it. -/
theorem m778_faces_below {d k : ℕ} {S T U : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T) :
    U ∈ faces778 T k ↔ U ∈ faces778 S k ∧ U ⊆ T := by
  rw [m778_mem_faces, m778_mem_faces]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans hTS, m778_face_trans h1 hT h2, h3⟩, h1⟩
  · rintro ⟨⟨h1, ⟨h2, L, a, h4, h5⟩, h3⟩, h6⟩
    exact ⟨h6, ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩, h3⟩

open Classical in
theorem m778_card_below {d k : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T) :
    ((faces778 S k).filter fun U => U ⊆ T).card = f778 T k := by
  rw [f778]
  congr 1
  ext U
  rw [Finset.mem_filter, m778_faces_below hTS hT]

/-- All functionals that vanish on an edge direction are combinations of two. -/
theorem m778_two_functionals {G : Finset (Pt778 3)} (hG : dim778 G = 1) {L : Pt778 3 →ₗ[ℝ] ℝ}
    (hL0 : L ≠ 0) (hL : ∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), L v = 0) :
    ∃ M : Pt778 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), M v = 0) ∧
      (∀ p q : ℝ, p • L + q • M = 0 → p = 0 ∧ q = 0) ∧
      ∀ N : Pt778 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt778 3)), N v = 0) →
        ∃ p q : ℝ, N = p • L + q • M := by
  set V := vectorSpan ℝ (G : Set (Pt778 3)) with hV
  set W : Submodule ℝ (Module.Dual ℝ (Pt778 3)) := V.dualAnnihilator with hW
  have hmem : ∀ N : Pt778 3 →ₗ[ℝ] ℝ, N ∈ W ↔ ∀ v ∈ V, N v = 0 := fun N =>
    Submodule.mem_dualAnnihilator N
  have h1 : Module.finrank ℝ V + Module.finrank ℝ W = 3 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_fin_fun ℝ)
  have h2 : Module.finrank ℝ V = 1 := hG
  have h4 : Module.finrank ℝ W = 2 := by omega
  have hLW : L ∈ W := (hmem L).2 hL
  have hne : (⟨L, hLW⟩ : W) ≠ 0 := fun h => hL0 (congrArg Subtype.val h)
  have h5 : 1 < Module.finrank ℝ W := by omega
  obtain ⟨M, hM⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := W) h5 hne
  refine ⟨M.1, (hmem _).1 M.2, ?_, ?_⟩
  · intro p q h
    exact LinearIndependent.pair_iff.1 hM p q (Subtype.ext h)
  · intro N hN
    have h5 := hM.span_eq_top_of_card_eq_finrank (by simp [h4])
    have h6 : (⟨N, (hmem N).2 hN⟩ : W) ∈ Submodule.span ℝ (Set.range ![⟨L, hLW⟩, M]) := by
      rw [h5]
      trivial
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h6
    obtain ⟨p, q, h7⟩ := h6
    exact ⟨p, q, (congrArg Subtype.val h7).symm⟩

open Classical in
/-- An edge of a three-dimensional polytope is on exactly two facets. -/
theorem m778_two_facets {S G : Finset (Pt778 3)} (hS : dim778 S = 3) (hG : G ∈ faces778 S 1) :
    ((faces778 S 2).filter fun F => G ⊆ F).card = 2 := by
  obtain ⟨hGS, ⟨⟨g, hg⟩, L, a, hL, hLG⟩, hGd⟩ := m778_mem_faces.1 hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  -- a functional with one value on `S` is zero
  have htop : vectorSpan ℝ (S : Set (Pt778 3)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hS)
  have hzero : ∀ N : Pt778 3 →ₗ[ℝ] ℝ, (∀ s ∈ S, N s = N g) → N = 0 := by
    intro N hN
    have h1 := m778_vanish hN
    rw [htop] at h1
    exact LinearMap.ext fun v => h1 v trivial
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h1 : G = S := by
      refine hGS.antisymm fun s hs => (hLG s hs).2 ?_
      rw [← hLg]
      rfl
    rw [h1] at hGd
    omega
  obtain ⟨M, hM, hind, hall⟩ := m778_two_functionals hGd hL0
    (m778_vanish fun x hx => (hLG x (hGS hx)).1 hx)
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 := hM _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [vsub_eq_sub, map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt778 3 → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m778_dim_mono h
    omega
  obtain ⟨u, hu, humax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hu hl
  -- the face given by a supporting slope
  set F : ℝ → Finset (Pt778 3) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  -- not all slopes agree
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : M + c • L = 0 := by
      refine hzero _ fun s hs => ?_
      rw [← h] at hs
      obtain ⟨hs, h2 | h2⟩ := (hmemF c s).1 hs
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s h2, (hLG s hs).1 h2, hLg]
      · by_cases hsG : s ∈ G
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s hsG, (hLG s hs).1 hsG, hLg]
        · have h3 := hrs s hs hsG
          rw [h2] at h3
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
          linarith
    have h2 := hind c 1 (by rw [one_smul, add_comm]; exact h1)
    exact one_ne_zero h2.2
  have hsupp : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) → F c ∈ faces778 S 2 := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    have hsup : supporting778 S (F c) := by
      refine ⟨⟨g, hGF c hg⟩, ?_⟩
      rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    refine m778_mem_faces.2 ⟨hFS c, hsup, ?_⟩
    have h1 : dim778 (F c) < 3 := by
      by_contra h
      exact hFne c (m778_face_full (hFS c) hsup (by omega))
    have h2 : 1 < dim778 (F c) := by
      by_contra h
      have h3 := m778_span_eq_of_dim_le (hGF c) (by omega)
      have h4 := m778_vanish fun x hx => (hLG x (hGS hx)).1 hx
      rw [h3] at h4
      have h5 := h4 _ (vsub_mem_vectorSpan ℝ
        (Finset.mem_coe.2 ((hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩)) (Finset.mem_coe.2 (hGF c hg)))
      rw [vsub_eq_sub, map_sub, hLg] at h5
      exact hs₀G ((hLG s₀ hs₀).2 (by linarith))
    omega
  have hu' : ∀ s ∈ S, s ∉ G → r s ≤ r u := fun s hs hsG =>
    humax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hFu := hsupp (r u) ⟨u, hu.1, hu.2, rfl⟩ (Or.inl hu')
  have hFl := hsupp (r l) ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl')
  have hul : r u ≠ r l := by
    intro h
    refine hFne (r u) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
    by_cases hsG : s ∈ G
    · exact Or.inl hsG
    · exact Or.inr (le_antisymm (hu' s hs hsG) (h ▸ hl' s hs hsG))
  have hFul : F (r u) ≠ F (r l) := by
    intro h
    have h1 : u ∈ F (r u) := (hmemF _ u).2 ⟨hu.1, Or.inr rfl⟩
    rw [h] at h1
    rcases ((hmemF _ u).1 h1).2 with h2 | h2
    · exact hu.2 h2
    · exact hul h2
  have hkey : (faces778 S 2).filter (fun F => G ⊆ F) = {F (r u), F (r l)} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hGT⟩
      obtain ⟨hTS, ⟨-, N, b, hN, hNT⟩, hTd⟩ := m778_mem_faces.1 hT
      have hNG : ∀ x ∈ G, N x = b := fun x hx => (hNT x (hGS hx)).1 (hGT hx)
      obtain ⟨p, q, hpq⟩ := hall N (m778_vanish hNG)
      have hNs : ∀ s ∈ S, s ∉ G → N s - b = (q * r s - p) * (a - L s) := by
        intro s hs hsG
        have h1 := hrs s hs hsG
        rw [← hNG g hg, hpq]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
        linear_combination q * h1
      have hle : ∀ s ∈ S, s ∉ G → q * r s ≤ p := by
        intro s hs hsG
        have h1 := hNs s hs hsG
        have h2 := hN s hs
        have h3 := hpos s hs hsG
        by_contra h
        push Not at h
        have := mul_pos (sub_pos.2 h) h3
        linarith
      have hiff : ∀ s ∈ S, s ∉ G → (s ∈ T ↔ q * r s = p) := by
        intro s hs hsG
        rw [hNT s hs]
        have h1 := hNs s hs hsG
        have h3 := hpos s hs hsG
        constructor
        · intro h
          rw [h, sub_self] at h1
          rcases mul_eq_zero.1 h1.symm with h4 | h4 <;> linarith
        · intro h
          rw [h, sub_self, zero_mul] at h1
          linarith
      -- `T` has a point outside `G`
      obtain ⟨s₀, hs₀T, hs₀G⟩ : ∃ s ∈ T, s ∉ G := by
        by_contra h
        push Not at h
        have := m778_dim_mono (show T ⊆ G from h)
        omega
      have hs₀S := hTS hs₀T
      have hs₀ := (hiff s₀ hs₀S hs₀G).1 hs₀T
      have hTF : q ≠ 0 → T = F (r s₀) := by
        intro hq
        ext s
        rw [hmemF]
        by_cases hsG : s ∈ G
        · simp [hsG, hGT hsG, hGS hsG]
        · constructor
          · intro hs
            refine ⟨hTS hs, Or.inr (mul_left_cancel₀ hq ?_)⟩
            rw [(hiff s (hTS hs) hsG).1 hs, hs₀]
          · rintro ⟨hs, h⟩
            refine (hiff s hs hsG).2 ?_
            rw [h.resolve_left hsG, hs₀]
      rcases lt_trichotomy q 0 with hq | hq | hq
      · right
        rw [hTF hq.ne]
        congr 1
        refine le_antisymm ?_ (hl' s₀ hs₀S hs₀G)
        have h1 := hle l hl.1 hl.2
        by_contra h
        push Not at h
        nlinarith
      · exfalso
        have hp : p = 0 := by rw [← hs₀, hq, zero_mul]
        have h1 : T = S := by
          refine hTS.antisymm fun s hs => ?_
          by_cases hsG : s ∈ G
          · exact hGT hsG
          · exact (hiff s hs hsG).2 (by rw [hq, hp, zero_mul])
        rw [h1] at hTd
        omega
      · left
        rw [hTF hq.ne']
        congr 1
        refine le_antisymm (hu' s₀ hs₀S hs₀G) ?_
        have h1 := hle u hu.1 hu.2
        by_contra h
        push Not at h
        nlinarith
    · rintro (rfl | rfl)
      · exact ⟨hFu, hGF _⟩
      · exact ⟨hFl, hGF _⟩
  rw [hkey, Finset.card_pair hFul]

/-! Faces of neighbouring dimensions -/

theorem m778_face_restrict {d : ℕ} {S T U : Finset (Pt778 d)} (hTS : T ⊆ S) (_hUT : U ⊆ T)
    (hU : supporting778 S U) : supporting778 T U := by
  obtain ⟨h2, L, a, h4, h5⟩ := hU
  exact ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩

theorem m778_dim_lt {d : ℕ} {S T : Finset (Pt778 d)} (hTS : T ⊆ S) (hT : supporting778 S T)
    (hne : T ≠ S) : dim778 T < dim778 S := by
  by_contra h
  exact hne (m778_face_full hTS hT (by omega))

theorem m778_dim_single {d : ℕ} (x : Pt778 d) : dim778 ({x} : Finset (Pt778 d)) = 0 := by
  unfold dim778
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

theorem m778_eq_single {d : ℕ} {T : Finset (Pt778 d)} (hd : dim778 T = 0) {v : Pt778 d} (hv : v ∈ T) :
    T = {v} := by
  have h1 : vectorSpan ℝ (T : Set (Pt778 d)) = ⊥ := Submodule.finrank_eq_zero.1 hd
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have h2 := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hv)
    rw [h1, Submodule.mem_bot, vsub_eq_sub] at h2
    exact sub_eq_zero.1 h2
  · rintro rfl
    exact hv

/-- Every nonempty finite set has a vertex. -/
theorem m778_exists_vertex {d : ℕ} : ∀ (n : ℕ) (S : Finset (Pt778 d)), S.card = n → S.Nonempty →
    ∃ v ∈ S, supporting778 S {v} := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    by_cases h : ∀ x ∈ S, ∀ y ∈ S, x = y
    · obtain ⟨v, hv⟩ := hS
      have : S = {v} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => h x hx v hv, fun hx => hx ▸ hv⟩
      refine ⟨v, hv, ?_⟩
      rw [this]
      exact m778_self_face (Finset.singleton_nonempty v)
    · push Not at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun z => z i) hS
      set T := S.filter fun z => z i = m i with hT
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hmT : m ∈ T := Finset.mem_filter.2 ⟨hm, rfl⟩
      have hTf : supporting778 S T := by
        refine ⟨⟨m, hmT⟩, LinearMap.proj i, m i, fun z hz => hmax z hz, fun z hz => ?_⟩
        simp only [hT, Finset.mem_filter, hz, true_and, LinearMap.proj_apply]
      have hlt : T.card < S.card := by
        refine Finset.card_lt_card ⟨hTS, fun h => hi ?_⟩
        rw [(Finset.mem_filter.1 (h hx)).2, (Finset.mem_filter.1 (h hy)).2]
      obtain ⟨v, hv, hvT⟩ := ih T.card (by omega) T rfl ⟨m, hmT⟩
      exact ⟨v, hTS hv, m778_face_trans (Finset.singleton_subset_iff.2 hv) hTf hvT⟩

theorem m778_exists_small {ι : Type*} (P : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ P, 0 < f i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ P, e * g i ≤ f i := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j P _ ih =>
    obtain ⟨e, he, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj := h j (Finset.mem_insert_self _ _)
    have hp : 0 < f j / (|g j| + 1) := by positivity
    refine ⟨min e (f j / (|g j| + 1)), lt_min he hp, fun i hi => ?_⟩
    have hm : 0 < min e (f j / (|g j| + 1)) := lt_min he hp
    rcases Finset.mem_insert.1 hi with rfl | hi
    · calc min e (f i / (|g i| + 1)) * g i ≤ min e (f i / (|g i| + 1)) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g i)]) hm.le
        _ ≤ f i / (|g i| + 1) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = f i := by field_simp
    · rcases le_or_gt (g i) 0 with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos hm.le h2).trans
          (h i (Finset.mem_insert_of_mem hi)).le
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le).trans (h1 i hi)

/-- Two steps below the top there are two different faces above a given face. -/
theorem m778_two_between {d : ℕ} {S G : Finset (Pt778 d)} (hGS : G ⊆ S) (hG : supporting778 S G)
    (hd : dim778 G + 2 ≤ dim778 S) :
    ∃ A B : Finset (Pt778 d), (A ⊆ S ∧ supporting778 S A ∧ G ⊆ A ∧ A ≠ G ∧ A ≠ S) ∧
      (B ⊆ S ∧ supporting778 S B ∧ G ⊆ B ∧ B ≠ G ∧ B ≠ S) ∧ A ≠ B := by
  classical
  obtain ⟨⟨g, hg⟩, L, a, hL, hLG⟩ := hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  set V := vectorSpan ℝ (G : Set (Pt778 d)) with hV
  set U := vectorSpan ℝ (S : Set (Pt778 d)) with hU
  -- a direction of `S` on which `L` is zero and that is not a direction of `G`
  obtain ⟨u, huU, huL, huV⟩ : ∃ u ∈ U, L u = 0 ∧ u ∉ V := by
    by_contra h
    push Not at h
    have h1 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) +
        Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) = Module.finrank ℝ U :=
      LinearMap.finrank_range_add_finrank_ker (L.domRestrict U)
    have h2 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    have h3 : (LinearMap.ker (L.domRestrict U)).map U.subtype ≤ V := by
      rintro _ ⟨⟨x, hxU⟩, hx, rfl⟩
      exact h x hxU hx
    have h4 : Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) ≤ Module.finrank ℝ V := by
      rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker (L.domRestrict U))]
      exact Submodule.finrank_mono h3
    have h5 : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ U := hd
    omega
  obtain ⟨M, hMu, hMV⟩ := Submodule.exists_le_ker_of_notMem huV
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 : M (x - g) = 0 :=
      hMV (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt778 d → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m778_dim_mono h
    omega
  obtain ⟨p, hp, hpmax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hp hl
  set F : ℝ → Finset (Pt778 d) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : ∀ s ∈ S, (M + c • L) s = M g + c * a := by
      intro s hs
      rw [← h] at hs
      obtain ⟨hs, h2⟩ := (hmemF c s).1 hs
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hsG : s ∈ G
      · rw [hMG s hsG, (hLG s hs).1 hsG]
      · have h3 := hrs s hs hsG
        rw [h2.resolve_left hsG] at h3
        linarith
    have h2 := m778_vanish h1 u huU
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huL, mul_zero,
      add_zero] at h2
    exact hMu h2
  have hkey : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) →
      F c ⊆ S ∧ supporting778 S (F c) ∧ G ⊆ F c ∧ F c ≠ G ∧ F c ≠ S := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    refine ⟨hFS c, ⟨⟨g, hGF c hg⟩, ?_⟩, hGF c, fun h => hs₀G ?_, hFne c⟩
    · rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    · rw [← h]
      exact (hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩
  have hp' : ∀ s ∈ S, s ∉ G → r s ≤ r p := fun s hs hsG =>
    hpmax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  refine ⟨F (r p), F (r l), hkey _ ⟨p, hp.1, hp.2, rfl⟩ (Or.inl hp'),
    hkey _ ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl'), fun h => ?_⟩
  have h1 : p ∈ F (r p) := (hmemF _ p).2 ⟨hp.1, Or.inr rfl⟩
  rw [h] at h1
  have h2 := ((hmemF _ p).1 h1).2.resolve_left hp.2
  refine hFne (r p) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
  by_cases hsG : s ∈ G
  · exact Or.inl hsG
  · exact Or.inr (le_antisymm (hp' s hs hsG) (h2 ▸ hl' s hs hsG))

/-- Two different faces of the same dimension meet in a face of smaller dimension. -/
theorem m778_inter_face {d k : ℕ} {S A B : Finset (Pt778 d)} [DecidableEq (Pt778 d)]
    (hA : A ∈ faces778 S k) (hB : B ∈ faces778 S k) (hne : A ≠ B) (hAB : (A ∩ B).Nonempty) :
    A ∩ B ⊆ S ∧ supporting778 S (A ∩ B) ∧ dim778 (A ∩ B) < k := by
  obtain ⟨hAS, ⟨hA1, L, a, hL, hLA⟩, hAd⟩ := m778_mem_faces.1 hA
  obtain ⟨hBS, ⟨hB1, M, b, hM, hMB⟩, hBd⟩ := m778_mem_faces.1 hB
  have hsub : A ∩ B ⊆ S := Finset.inter_subset_left.trans hAS
  have hsup : supporting778 S (A ∩ B) := by
    refine ⟨hAB, L + M, a + b, fun x hx => add_le_add (hL x hx) (hM x hx), fun x hx => ?_⟩
    rw [Finset.mem_inter, hLA x hx, hMB x hx, LinearMap.add_apply]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      have h1 := hL x hx
      have h2 := hM x hx
      constructor <;> linarith
  refine ⟨hsub, hsup, ?_⟩
  by_contra h
  have h1 : A ∩ B = A := m778_face_full Finset.inter_subset_left
    (m778_face_restrict hAS Finset.inter_subset_left hsup) (by omega)
  have h2 : A ⊆ B := fun x hx => (Finset.mem_inter.1 (h1.symm ▸ hx)).2
  exact hne (m778_face_full h2 (m778_face_restrict hBS h2 ⟨hA1, L, a, hL, hLA⟩) (by omega))

/-- A vertex of a polygon is on two edges. -/
theorem m778_polygon_edges {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 2) {v : Pt778 d} (hv : v ∈ S)
    (hvS : supporting778 S {v}) :
    ∃ A ∈ faces778 S 1, ∃ B ∈ faces778 S 1, v ∈ A ∧ v ∈ B ∧ A ≠ B := by
  obtain ⟨A, B, ⟨hA1, hA2, hA3, hA4, hA5⟩, ⟨hB1, hB2, hB3, hB4, hB5⟩, hAB⟩ :=
    m778_two_between (Finset.singleton_subset_iff.2 hv) hvS (by rw [m778_dim_single]; omega)
  have h1 := m778_dim_lt hA3 (m778_face_restrict hA1 hA3 hvS) hA4.symm
  have h2 := m778_dim_lt hB3 (m778_face_restrict hB1 hB3 hvS) hB4.symm
  have h3 := m778_dim_lt hA1 hA2 hA5
  have h4 := m778_dim_lt hB1 hB2 hB5
  rw [m778_dim_single] at h1 h2
  exact ⟨A, m778_mem_faces.2 ⟨hA1, hA2, by omega⟩, B, m778_mem_faces.2 ⟨hB1, hB2, by omega⟩,
    Finset.singleton_subset_iff.1 hA3, Finset.singleton_subset_iff.1 hB3, hAB⟩

/-- A one-dimensional face has a second vertex. -/
theorem m778_other_vertex {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 1) (v : Pt778 d) :
    ∃ w ∈ S, supporting778 S {w} ∧ w ≠ v := by
  classical
  have h1 : 1 < (faces778 S 0).card := by
    have := m778_euler1 hS
    unfold f778 at this
    omega
  obtain ⟨W, hW, hWv⟩ := Finset.exists_mem_ne h1 {v}
  obtain ⟨hWS, hWs, hWd⟩ := m778_mem_faces.1 hW
  obtain ⟨w, hw⟩ := hWs.1
  have h2 := m778_eq_single hWd hw
  refine ⟨w, hWS hw, h2 ▸ hWs, fun h => hWv ?_⟩
  rw [h2, h]

/-- A polygon has at least three vertices. -/
theorem m778_polygon_three {d : ℕ} {S : Finset (Pt778 d)} (hS : dim778 S = 2) : 3 ≤ f778 S 0 := by
  classical
  obtain ⟨v, hv, hvS⟩ := m778_exists_vertex _ S rfl (m778_nonempty_of_dim hS)
  obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m778_polygon_edges hS hv hvS
  obtain ⟨hAS, hAs, hAd⟩ := m778_mem_faces.1 hA
  obtain ⟨hBS, hBs, hBd⟩ := m778_mem_faces.1 hB
  obtain ⟨x, hx, hxA, hxv⟩ := m778_other_vertex hAd v
  obtain ⟨y, hy, hyB, hyv⟩ := m778_other_vertex hBd v
  have hxy : x ≠ y := by
    rintro rfl
    have hvm : v ∈ A ∩ B := Finset.mem_inter.2 ⟨hvA, hvB⟩
    obtain ⟨-, -, h1⟩ := m778_inter_face hA hB hAB ⟨v, hvm⟩
    have h2 := m778_eq_single (by omega) hvm
    have h3 : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hx, hy⟩
    rw [h2, Finset.mem_singleton] at h3
    exact hxv h3
  have hmem : ∀ {z : Pt778 d}, z ∈ S → supporting778 S {z} → {z} ∈ faces778 S 0 := fun hz h =>
    m778_mem_faces.2 ⟨Finset.singleton_subset_iff.2 hz, h, m778_dim_single _⟩
  have h1 := hmem hv hvS
  have h2 := hmem (hAS hx) (m778_face_trans (Finset.singleton_subset_iff.2 hx) hAs hxA)
  have h3 := hmem (hBS hy) (m778_face_trans (Finset.singleton_subset_iff.2 hy) hBs hyB)
  have h4 : ({{v}, {x}, {y}} : Finset (Finset (Pt778 d))) ⊆ faces778 S 0 := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> assumption
  have h5 : ({{v}, {x}, {y}} : Finset (Finset (Pt778 d))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simpa using hxv.symm, by simpa using hyv.symm, by simpa using hxy, rfl⟩
  rw [f778, ← h5]
  exact Finset.card_le_card h4

/-- A proper face is in a facet. -/
theorem m778_in_facet {d : ℕ} {S T : Finset (Pt778 d)} (hS : dim778 S = 3) (hTS : T ⊆ S)
    (hT : supporting778 S T) (hne : T ≠ S) : ∃ F ∈ faces778 S 2, T ⊆ F := by
  have step : ∀ U : Finset (Pt778 d), U ⊆ S → supporting778 S U → dim778 U ≤ 1 →
      ∃ A, A ⊆ S ∧ supporting778 S A ∧ U ⊆ A ∧ dim778 U < dim778 A ∧ dim778 A < 3 := by
    intro U hUS hU hd
    obtain ⟨A, -, ⟨hA1, hA2, hA3, hA4, hA5⟩, -, -⟩ := m778_two_between hUS hU (by omega)
    exact ⟨A, hA1, hA2, hA3, m778_dim_lt hA3 (m778_face_restrict hA1 hA3 hU) hA4.symm,
      hS ▸ m778_dim_lt hA1 hA2 hA5⟩
  have h1 := m778_dim_lt hTS hT hne
  by_cases h2 : dim778 T = 2
  · exact ⟨T, m778_mem_faces.2 ⟨hTS, hT, h2⟩, subset_rfl⟩
  · obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := step T hTS hT (by omega)
    by_cases h3 : dim778 A = 2
    · exact ⟨A, m778_mem_faces.2 ⟨hA1, hA2, h3⟩, hA3⟩
    · obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := step A hA1 hA2 (by omega)
      exact ⟨B, m778_mem_faces.2 ⟨hB1, hB2, by omega⟩, hA3.trans hB3⟩

open Classical in
/-- A vertex of a three-dimensional polytope is on at least three edges. -/
theorem m778_three_edges {S : Finset (Pt778 3)} (hS : dim778 S = 3) {v : Pt778 3} (hv : v ∈ S)
    (hvS : supporting778 S {v}) : 3 ≤ ((faces778 S 1).filter fun G => v ∈ G).card := by
  have hlift : ∀ {F G : Finset (Pt778 3)}, F ∈ faces778 S 2 → G ∈ faces778 F 1 →
      G ∈ faces778 S 1 ∧ G ⊆ F := by
    intro F G hF hG
    obtain ⟨hFS, hFs, -⟩ := m778_mem_faces.1 hF
    exact (m778_faces_below hFS hFs).1 hG
  have hin : ∀ {F : Finset (Pt778 3)}, F ∈ faces778 S 2 → v ∈ F → ∀ G : Finset (Pt778 3),
      ∃ A ∈ faces778 S 1, A ⊆ F ∧ v ∈ A ∧ A ≠ G := by
    intro F hF hvF G
    obtain ⟨hFS, hFs, hFd⟩ := m778_mem_faces.1 hF
    obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m778_polygon_edges hFd hvF
      (m778_face_restrict hFS (Finset.singleton_subset_iff.2 hvF) hvS)
    by_cases h : A = G
    · exact ⟨B, (hlift hF hB).1, (hlift hF hB).2, hvB, fun h' => hAB (h.trans h'.symm)⟩
    · exact ⟨A, (hlift hF hA).1, (hlift hF hA).2, hvA, h⟩
  obtain ⟨F₀, hF₀, hvF₀⟩ := m778_in_facet hS (Finset.singleton_subset_iff.2 hv) hvS (by
    intro h
    rw [← h, m778_dim_single] at hS
    omega)
  obtain ⟨G, hG, hGF₀, hvG, -⟩ := hin hF₀ (Finset.singleton_subset_iff.1 hvF₀) ∅
  have h2 := m778_two_facets hS hG
  obtain ⟨A, B, hAB, hfil⟩ := Finset.card_eq_two.1 h2
  have hA : A ∈ (faces778 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  have hB : B ∈ (faces778 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  rw [Finset.mem_filter] at hA hB
  obtain ⟨P, hP, hPA, hvP, hPG⟩ := hin hA.1 (hA.2 hvG) G
  obtain ⟨Q, hQ, hQB, hvQ, hQG⟩ := hin hB.1 (hB.2 hvG) G
  have hPQ : P ≠ Q := by
    rintro rfl
    obtain ⟨h3, h4, h5⟩ := m778_inter_face hA.1 hB.1 hAB ⟨v, Finset.mem_inter.2 ⟨hA.2 hvG, hB.2 hvG⟩⟩
    have h6 : ∀ R ∈ faces778 S 1, R ⊆ A → R ⊆ B → R = A ∩ B := by
      intro R hR hRA hRB
      obtain ⟨hR1, hR2, hR3⟩ := m778_mem_faces.1 hR
      have h7 := Finset.subset_inter hRA hRB
      exact m778_face_full h7 (m778_face_restrict h3 h7 hR2) (by omega)
    exact hPG ((h6 P hP hPA hQB).trans (h6 G hG hA.2 hB.2).symm)
  have h3 : ({G, P, Q} : Finset (Finset (Pt778 3))) ⊆ (faces778 S 1).filter fun G => v ∈ G := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_filter]
    rcases hT with rfl | rfl | rfl
    · exact ⟨hG, hvG⟩
    · exact ⟨hP, hvP⟩
    · exact ⟨hQ, hvQ⟩
  have h4 : ({G, P, Q} : Finset (Finset (Pt778 3))).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hPG.symm, hQG.symm, hPQ, rfl⟩
  exact h4.symm.le.trans (Finset.card_le_card h3)

/-- The number of pairs of an edge and a facet. -/
theorem m778_edge_facet_count {S : Finset (Pt778 3)} (hS : dim778 S = 3) :
    ∑ F ∈ faces778 S 2, f778 F 0 = 2 * f778 S 1 := by
  classical
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := faces778 S 2) (t := faces778 S 1) (fun F G : Finset (Pt778 3) => G ⊆ F)
  have h2 : ∀ F ∈ faces778 S 2, (Finset.bipartiteAbove (fun F G : Finset (Pt778 3) => G ⊆ F)
      (faces778 S 1) F).card = f778 F 0 := by
    intro F hF
    obtain ⟨hFS, hFs, hFd⟩ := m778_mem_faces.1 hF
    rw [m778_euler2 hFd, ← m778_card_below hFS hFs]
    exact congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])
  have h3 : ∀ G ∈ faces778 S 1, (Finset.bipartiteBelow (fun F G : Finset (Pt778 3) => G ⊆ F)
      (faces778 S 2) G).card = 2 := by
    intro G hG
    exact (congrArg Finset.card (by ext F; simp [Finset.bipartiteBelow])).trans (m778_two_facets hS hG)
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h1
  rw [h1, f778, mul_comm]

/-- Every three-dimensional polytope has a two-dimensional face with at most five vertices. -/
theorem m778_small_face {S : Finset (Pt778 3)} (hS : dim778 S = 3) :
    ∃ T ∈ faces778 S 2, 3 ≤ f778 T 0 ∧ f778 T 0 ≤ 5 := by
  classical
  by_contra hcon
  have h6 : ∀ F ∈ faces778 S 2, 6 ≤ f778 F 0 := by
    intro F hF
    have h3 := m778_polygon_three (m778_mem_faces.1 hF).2.2
    by_contra h
    exact hcon ⟨F, hF, h3, by omega⟩
  have h1 : f778 S 2 * 6 ≤ 2 * f778 S 1 := by
    rw [← m778_edge_facet_count hS, f778, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h6
  have h2 : f778 S 0 * 3 ≤ f778 S 1 * 2 := by
    refine Finset.card_mul_le_card_mul (s := faces778 S 0) (t := faces778 S 1)
      (fun V G : Finset (Pt778 3) => V ⊆ G) ?_ ?_
    · intro V hV
      obtain ⟨hVS, hVs, hVd⟩ := m778_mem_faces.1 hV
      obtain ⟨v, hv⟩ := hVs.1
      have h3 := m778_eq_single hVd hv
      subst h3
      exact (m778_three_edges hS (hVS hv) hVs).trans
        (le_of_eq (congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])))
    · intro G hG
      obtain ⟨hGS, hGs, hGd⟩ := m778_mem_faces.1 hG
      rw [← m778_euler1 hGd, ← m778_card_below hGS hGs]
      exact le_of_eq (congrArg Finset.card (by ext V; simp [Finset.bipartiteBelow]))
  have h0 := m778_euler3 hS
  omega

theorem wishpool_solution : wishpool_target_prop := fun _S hS => m778_small_face hS
