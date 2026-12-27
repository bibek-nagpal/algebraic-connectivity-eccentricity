import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# A lower bound on algebraic connectivity from eccentricity counts

Conjecture 1 of W. Barrett, E. Evans, H. T. Hall and M. Kempton, "New conjectures on algebraic
connectivity and the Laplacian spread of graphs", arXiv:2201.04225.

For a graph `G` on `n` vertices let `D(G)` be the set of vertices with some vertex at distance at
least 3, and let `k = |D(G)| / 2`. Then `λ₂(G) ≥ ((n-k+1) - √((n-k+1)² - 4(n-2k))) / 2`.

* `EccBound.core`: the main inequality, for a scaled eigenvector.
* `EccBound.algebraic_connectivity_bound`: the conjecture, with `λ₂` the second smallest Laplacian
  eigenvalue. Connectedness is not needed.
* `EccBound.rayleigh_bound`: the same bound for `λ₂` defined by Rayleigh quotients.
* `EccBound.equality_iff`: for a connected graph with `D(G)` nonempty, equality holds exactly for the
  graphs described by `EccBound.Extremal`.

`k` is a real number, so it is a half-integer when `|D(G)|` is odd.

The imports are restricted to what is needed, so that the file can be checked with little memory.
Checked with Lean 4.38.0-rc2 and Mathlib commit 0388df2cc3f6166b1b91d4bbbeb6c975f608e860.
-/

/-!
# A lower bound on algebraic connectivity from eccentricity counts

Conjecture 1 of W. Barrett, E. Evans, H. T. Hall and M. Kempton, "New conjectures on algebraic
connectivity and the Laplacian spread of graphs", arXiv:2201.04225.

For a graph `G` on `n` vertices let `D(G)` be the set of vertices with some vertex at distance at
least 3, and let `k = |D(G)| / 2`. Then `λ₂(G) ≥ ((n-k+1) - √((n-k+1)² - 4(n-2k))) / 2`.

* `EccBound.core`: the main inequality, for a scaled eigenvector.
* `EccBound.algebraic_connectivity_bound`: the conjecture, with `λ₂` the second smallest Laplacian
  eigenvalue. Connectedness is not needed.
* `EccBound.rayleigh_bound`: the same bound for `λ₂` defined by Rayleigh quotients.

`k` is a real number, so it is a half-integer when `|D(G)|` is odd. The classification of the
graphs attaining equality is not formalised here.

The imports are restricted to what is needed, so that the file can be checked with little memory.
Checked with Lean 4.38.0-rc2 and Mathlib commit 0388df2cc3f6166b1b91d4bbbeb6c975f608e860.
-/

open Finset Matrix

namespace EccBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Summation by parts for an eigenvector `x` of the Laplacian. -/
lemma energy {x : V → ℝ} {l : ℝ}
    (hx : ∀ v, ∑ w, (if G.Adj v w then x v - x w else 0) = l * x v) (g : V → ℝ) :
    ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * (g v - g w) else 0) = 2 * (l * ∑ v, x v * g v) := by
  have h1 : ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * g v else 0) = l * ∑ v, x v * g v := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, ← hx v, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have h2 : ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * g w else 0) = -(l * ∑ v, x v * g v) := by
    rw [← h1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    simp only [G.adj_comm w v]
    split_ifs <;> ring
  have h3 : ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * (g v - g w) else 0)
      = ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * g v else 0)
        - ∑ v, ∑ w, (if G.Adj v w then (x v - x w) * g w else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [h3, h1, h2]; ring

omit [DecidableEq V] in
/-- Values of `x` near a maximum. -/
lemma near_max {x : V → ℝ} {l : ℝ}
    (hx : ∀ v, ∑ w, (if G.Adj v w then x v - x w else 0) = l * x v) {p : V}
    (hp : ∀ v, x v ≤ x p) (S : Finset V) (hS : ∀ v ∈ S, G.Adj p v) :
    ∑ v ∈ S, (x p - x v) ≤ l * x p := by
  rw [← hx p, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => by simpa using hS v hv) fun v _ _ => ?_
  linarith [hp v]

omit [DecidableEq V] in
/-- The inner vertices on one side: total excess. -/
lemma excess {x : V → ℝ} {l : ℝ}
    (hx : ∀ v, ∑ w, (if G.Adj v w then x v - x w else 0) = l * x v) {p : V}
    (hp : ∀ v, x v ≤ x p) (S : Finset V) (hS : ∀ v ∈ S, G.Adj p v) :
    ((S.card : ℝ) - 1) * (l * x p) ≤ ∑ v ∈ S, (x v - (1 - l) * x p) := by
  have := near_max G hx hp S hS
  have e : ∑ v ∈ S, (x v - (1 - l) * x p) = S.card * (l * x p) - ∑ v ∈ S, (x p - x v) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e]; linarith

/-- What equality in `core` says about the eigenvector `x` and the edges of `G`. Here `C` is the set
of central vertices, `p` and `q` are the positions of the maximum and minimum of `x`. -/
def Tight (x : V → ℝ) (a : ℝ) (p q : V) (C : Finset V) : Prop :=
  0 < 1 - (1 - a) ∧ 0 < 1 - a ∧ ∃ u w,
    (C.filter fun v => G.Adj p v) = {u} ∧ (C.filter fun v => G.Adj q v) = {w} ∧
    x u = a ∧ x w = -a ∧
    (∀ v ∈ C, ¬ (G.Adj p v ∨ G.Adj q v) → x v = 0) ∧
    (∀ v ∉ C, x v = 1 ∨ x v = -1) ∧
    (∀ v ∉ C, ∀ z ∉ C, G.Adj v z → x v = x z) ∧
    (∀ v ∉ C, ∀ z ∈ C, ¬ (G.Adj p z ∨ G.Adj q z) → ¬ G.Adj v z) ∧
    (∀ v ∉ C, G.Adj v u → x v = 1) ∧
    (∀ v ∉ C, G.Adj v w → x v = -1)

set_option maxHeartbeats 1000000 in
/-- Core inequality, for an eigenvector scaled so that `max - min = 2`.
`C` is any set of vertices from which every vertex is reachable in at most two steps. -/
theorem core {x : V → ℝ} {l : ℝ}
    (hx : ∀ v, ∑ w, (if G.Adj v w then x v - x w else 0) = l * x v)
    (hsum : ∑ v, x v = 0) (hl0 : 0 ≤ l) (hl1 : l < 1) {p q : V}
    (hp : ∀ v, x v ≤ x p) (hq : ∀ v, x q ≤ x v) (hpq : x p - x q = 2)
    (hp0 : 0 < x p) (hq0 : x q < 0) (C : Finset V)
    (hC : ∀ v ∈ C, ∀ u, u = v ∨ G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u) :
    (C.card : ℝ) * (1 - l) ≤ l * ((Cᶜ.card : ℝ) / 2 + (1 - l)) ∧
    (0 < l → (C.card : ℝ) * (1 - l) = l * ((Cᶜ.card : ℝ) / 2 + (1 - l)) →
      Tight G x (1 - l) p q C) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - l := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x p := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = -x q := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hbc : b + c = 2 := by linarith
  have hbc1 : b * c ≤ 1 := by nlinarith [sq_nonneg (b - c)]
  have hbc0 : 0 < b * c := mul_pos hb0 hc0
  have hxb : ∀ v, x v ≤ b := fun v => hb ▸ hp v
  have hxc : ∀ v, -c ≤ x v := fun v => by linarith [hq v]
  have hneg : ∀ v, ∑ w, (if G.Adj v w then (-x) v - (-x) w else 0) = l * (-x) v := by
    intro v
    have := hx v
    simp only [Pi.neg_apply, mul_neg, ← this, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hqneg : ∀ v, (-x) v ≤ (-x) q := fun v => by simpa using hq v
  have hP : ∀ v, G.Adj p v → a * b ≤ x v := by
    intro v hv
    have := near_max G hx hp {v} (by simpa using hv)
    simp only [sum_singleton] at this
    rw [ha, hb]; linarith
  have hM : ∀ v, G.Adj q v → x v ≤ -(a * c) := by
    intro v hv
    have := near_max G hneg hqneg {v} (by simpa using hv)
    simp only [sum_singleton, Pi.neg_apply] at this
    rw [ha, hc]; linarith
  have hab : 0 < a * b := mul_pos ha0 hb0
  have hac : 0 < a * c := mul_pos ha0 hc0
  have habc : a * b + a * c = 2 * a := by rw [← mul_add, hbc]; ring
  -- the truncation
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, g = fun v => max (-(a * c)) (min (a * b) (x v)) := ⟨_, rfl⟩
  have g1 : ∀ v, a * b ≤ x v → g v = a * b := by
    intro v h; simp only [hg]; rw [min_eq_left h, max_eq_right (by linarith)]
  have g2 : ∀ v, x v ≤ -(a * c) → g v = -(a * c) := by
    intro v h; simp only [hg]; rw [min_eq_right (by linarith), max_eq_left h]
  have g3 : ∀ v, -(a * c) ≤ x v → x v ≤ a * b → g v = x v := by
    intro v h h'; simp only [hg]; rw [min_eq_right h', max_eq_right h]
  have gle : ∀ v, g v ≤ a * b := fun v => by
    simp only [hg]; exact max_le (by linarith) (min_le_left _ _)
  have gge : ∀ v, -(a * c) ≤ g v := fun v => by simp only [hg]; exact le_max_left _ _
  have gmono : ∀ v w, 0 ≤ (x v - x w) * (g v - g w) := by
    intro v w
    have mono : ∀ v w, x v ≤ x w → g v ≤ g w := fun v w h => by
      simp only [hg]; exact max_le_max le_rfl (min_le_min le_rfl h)
    rcases le_total (x v) (x w) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [mono _ _ h])
    · exact mul_nonneg (by linarith) (by linarith [mono _ _ h])
  -- `x φ ≤ a b c` everywhere
  have hphi : ∀ v, x v * (g v - a * (b - c)) ≤ a * b * c := by
    intro v
    rcases le_total 0 (x v) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (gle v) h, mul_le_mul_of_nonneg_right (hxb v) hac.le]
    · nlinarith [mul_le_mul_of_nonneg_left (gge v) (neg_nonneg.2 h),
        mul_le_mul_of_nonneg_right (hxc v) hab.le]
  -- the shares
  let N : V → Prop := fun v => G.Adj p v ∨ G.Adj q v
  let m : ℝ := a * (b - c) / 2
  let s : V → V → ℝ := fun u w =>
    if N u then (if N w then (g u - g w) * (x u - m) else 0)
    else (if N w then (x u - x w) * (g u - g w) else (x u - x w) * (g u - g w) / 2)
  have hsT : ∀ u w, s u w + s w u = (x u - x w) * (g u - g w) := by
    intro u w; simp only [s]; split_ifs <;> ring
  have hs0 : ∀ u w, 0 ≤ s u w := by
    intro u w
    simp only [s]
    split_ifs with h1 h2 h3
    · rcases h1 with h1 | h1
      · have := hP u h1
        rw [g1 u this]
        exact mul_nonneg (by linarith [gle w]) (by simp only [m]; nlinarith)
      · have := hM u h1
        rw [g2 u this]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [gge w]) (by simp only [m]; nlinarith)
    · exact le_rfl
    · exact gmono u w
    · linarith [gmono u w]
  let F : V → ℝ := fun v => ∑ w, (if G.Adj v w then s v w else 0)
  have hF0 : ∀ v, 0 ≤ F v := fun v => sum_nonneg fun w _ => by
    split_ifs; exacts [hs0 v w, le_rfl]
  have hF1 : ∀ v w, G.Adj v w → s v w ≤ F v := by
    intro v w h
    have := single_le_sum (f := fun w => if G.Adj v w then s v w else 0)
      (fun w _ => by split_ifs; exacts [hs0 v w, le_rfl]) (mem_univ w)
    simpa [h] using this
  have hF2 : ∀ v w w', w ≠ w' → G.Adj v w → G.Adj v w' → s v w + s v w' ≤ F v := by
    intro v w w' hne h h'
    have := sum_le_sum_of_subset_of_nonneg (f := fun w => if G.Adj v w then s v w else 0)
      (subset_univ {w, w'}) (fun w _ _ => by split_ifs; exacts [hs0 v w, le_rfl])
    rw [sum_pair hne] at this
    simpa [h, h'] using this
  have hFsum : ∑ v, F v = l * ∑ v, x v * (g v - a * (b - c)) := by
    have e := energy G hx g
    have h1 : ∑ v, F v + ∑ v, F v = 2 * (l * ∑ v, x v * g v) := by
      rw [← e]
      have : ∑ v, F v = ∑ v, ∑ w, (if G.Adj v w then s w v else 0) := by
        simp only [F]; rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp only [G.adj_comm w v]
      nth_rewrite 2 [this]
      simp only [F]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      split_ifs
      · exact hsT v w
      · simp
    have h2 : ∑ v, x v * (g v - a * (b - c)) = ∑ v, x v * g v := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]; ring
    rw [h2]; linarith
  let R : V → ℝ := fun v => F v - l * (x v * (g v - a * (b - c)))
  have hR : ∑ v, R v = 0 := by
    simp only [R]; rw [sum_sub_distrib, ← mul_sum, hFsum]; ring
  have hpne : ∀ v, G.Adj p v → ¬ G.Adj q v := fun v h h' => by linarith [hP v h, hM v h']
  -- vertices outside `C`
  have hRD : ∀ v, -(l * (a * b * c)) ≤ R v := fun v => by
    simp only [R]; linarith [hF0 v, mul_le_mul_of_nonneg_left (hphi v) hl0]
  have hpv : ∀ v ∈ C, v ≠ p := by
    rintro v hv rfl
    rcases hC _ hv q with h | h | ⟨w, h, h'⟩
    · rw [h] at hq0; linarith
    · linarith [hP _ h]
    · exact hpne w h h'.symm
  have hqv : ∀ v ∈ C, v ≠ q := by
    rintro v hv rfl
    rcases hC _ hv p with h | h | ⟨w, h, h'⟩
    · rw [h] at hp0; linarith
    · linarith [hM _ h]
    · exact hpne w h'.symm h
  -- outer vertices
  have hRO' : ∀ v ∈ C, ¬ N v → ∃ e, 0 ≤ e ∧ 2 * a ^ 2 + e ≤ R v ∧
      (b = 1 → c = 1 → e = 0 → x v = 0) := by
    intro v hv hN
    have hN' := not_or.1 hN
    obtain ⟨w, hw, hwp⟩ : ∃ w, G.Adj v w ∧ G.Adj w p := by
      rcases hC v hv p with h | h | h
      · exact absurd h.symm (hpv v hv)
      · exact absurd h.symm hN'.1
      · exact h
    obtain ⟨w', hw', hwq⟩ : ∃ w, G.Adj v w ∧ G.Adj w q := by
      rcases hC v hv q with h | h | h
      · exact absurd h.symm (hqv v hv)
      · exact absurd h.symm hN'.2
      · exact h
    have xw := hP w hwp.symm
    have xw' := hM w' hwq.symm
    have hne : w ≠ w' := by rintro rfl; linarith
    have h2 := hF2 v w w' hne hw hw'
    have s1 : s v w = (x v - x w) * (g v - a * b) := by
      simp only [s]; rw [ite_eq_right hN, ite_eq_left (Or.inl hwp.symm), g1 w xw]
    have s2 : s v w' = (x v - x w') * (g v + a * c) := by
      simp only [s]; rw [ite_eq_right hN, ite_eq_left (Or.inr hwq.symm), g2 w' xw']; ring
    rw [s1, s2] at h2
    simp only [R]
    have hc2 : c = 2 - b := by linarith
    rcases le_total (x v) (-(a * c)) with h | h
    · rw [g2 v h] at h2 ⊢
      have k1 : 0 ≤ (x w - a * b) * (2 * a) := mul_nonneg (by linarith) (by linarith)
      have k2 : 0 ≤ (-(a * c) - x v) * (a * (2 - l * b)) :=
        mul_nonneg (by linarith) (mul_nonneg ha0.le (by nlinarith))
      have k3 : l * (b * c) ≤ 1 := by nlinarith
      have k4 : 0 ≤ a ^ 2 * (1 - l * (b * c)) := mul_nonneg (sq_nonneg a) (by linarith)
      have k5 := sq_nonneg a
      refine ⟨a ^ 2 * (1 - l * (b * c)), k4, by subst hc2; nlinarith, fun hb1 hc1 he => ?_⟩
      rw [hb1, hc1, mul_one, mul_one, ← ha] at he
      exact absurd he (by positivity)
    rcases le_total (a * b) (x v) with h' | h'
    · rw [g1 v h'] at h2 ⊢
      have k1 : 0 ≤ (-(a * c) - x w') * (2 * a) := mul_nonneg (by linarith) (by linarith)
      have k2 : 0 ≤ (x v - a * b) * (a * (2 - l * c)) :=
        mul_nonneg (by linarith) (mul_nonneg ha0.le (by nlinarith))
      have k3 : l * (b * c) ≤ 1 := by nlinarith
      have k4 : 0 ≤ a ^ 2 * (1 - l * (b * c)) := mul_nonneg (sq_nonneg a) (by linarith)
      have k5 := sq_nonneg a
      refine ⟨a ^ 2 * (1 - l * (b * c)), k4, by subst hc2; nlinarith, fun hb1 hc1 he => ?_⟩
      rw [hb1, hc1, mul_one, mul_one, ← ha] at he
      exact absurd he (by positivity)
    · rw [g3 v h h'] at h2 ⊢
      have k1 : 0 ≤ (x w - a * b) * (a * b - x v) := mul_nonneg (by linarith) (by linarith)
      have k2 : 0 ≤ (-(a * c) - x w') * (x v + a * c) := mul_nonneg (by linarith) (by linarith)
      have k3 : 0 ≤ (2 - l) * (x v - m) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have k4 : 0 ≤ l * m ^ 2 := mul_nonneg hl0 (sq_nonneg _)
      refine ⟨(2 - l) * (x v - m) ^ 2 + l * m ^ 2, by linarith,
        by simp only [m] at k3 k4 ⊢; subst hc2; nlinarith, fun hb1 hc1 he => ?_⟩
      have hm0 : m = 0 := by simp only [m]; rw [hb1, hc1]; ring
      rw [hm0] at he
      have h3 : (2 - l) * x v ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact pow_eq_zero_iff two_ne_zero |>.1 h4
  have hRO : ∀ v ∈ C, ¬ N v → 2 * a ^ 2 ≤ R v := fun v hv hN => by
    obtain ⟨e, h0, h1, -⟩ := hRO' v hv hN
    linarith
  -- inner vertices
  have hRP : ∀ v ∈ C, G.Adj p v →
      2 * a ^ 2 - l * (a ^ 2 * (b * c)) + a * (2 - l * c) * (x v - a * b) ≤ R v := by
    intro v hv hN
    obtain ⟨w, hw, hwq⟩ : ∃ w, G.Adj v w ∧ G.Adj w q := by
      rcases hC v hv q with h | h | h
      · exact absurd h.symm (hqv v hv)
      · exact absurd h.symm (hpne v hN)
      · exact h
    have h1 := hF1 v w hw
    have s1 : s v w = (a * b + a * c) * (x v - m) := by
      simp only [s]
      rw [ite_eq_left (Or.inl hN), ite_eq_left (Or.inr hwq.symm), g1 v (hP v hN), g2 w (hM w hwq.symm)]; ring
    rw [s1, habc] at h1
    simp only [R]
    rw [g1 v (hP v hN)]
    simp only [m] at h1
    have hc2 : c = 2 - b := by linarith
    subst hc2
    nlinarith
  have hRM : ∀ v ∈ C, G.Adj q v →
      2 * a ^ 2 - l * (a ^ 2 * (b * c)) + a * (2 - l * b) * (-x v - a * c) ≤ R v := by
    intro v hv hN
    obtain ⟨w, hw, hwp⟩ : ∃ w, G.Adj v w ∧ G.Adj w p := by
      rcases hC v hv p with h | h | h
      · exact absurd h.symm (hpv v hv)
      · exact absurd hN (hpne v h.symm)
      · exact h
    have h1 := hF1 v w hw
    have s1 : s v w = -(a * b + a * c) * (x v - m) := by
      simp only [s]
      rw [ite_eq_left (Or.inr hN), ite_eq_left (Or.inl hwp.symm), g2 v (hM v hN), g1 w (hP w hwp.symm)]; ring
    rw [s1, habc] at h1
    simp only [R]
    rw [g2 v (hM v hN)]
    simp only [m] at h1
    have hc2 : c = 2 - b := by linarith
    subst hc2
    nlinarith
  -- sums over the inner vertices of each side
  have side : ∀ (S : Finset V) (β γ : ℝ) (e : V → ℝ), 0 < β → 0 < γ → β + γ = 2 →
      ((S.card : ℝ) - 1) * (l * β) ≤ ∑ v ∈ S, e v →
      (∀ v ∈ S, 2 * a ^ 2 - l * (a ^ 2 * (β * γ)) + a * (2 - l * γ) * e v ≤ R v) →
      2 * a ^ 2 * S.card - l * (a ^ 2 * (β * γ)) ≤ ∑ v ∈ S, R v ∧
      2 * a ^ 2 * S.card - l * (a ^ 2 * (β * γ)) + ((S.card : ℝ) - 1) * (l * a * β * β)
        ≤ ∑ v ∈ S, R v := by
    intro S β γ e hβ hγ hβγ he hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [card_empty, sum_empty]
      have : 0 ≤ l * (a ^ 2 * (β * γ)) := by positivity
      have h7 : 0 ≤ l * a * β * β := by positivity
      push_cast; constructor <;> linarith
    have h1 := sum_le_sum hS
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 : 0 ≤ a * (2 - l * γ) := mul_nonneg ha0.le (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_left he h2
    have h4 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
    have h5 : 0 ≤ ((S.card : ℝ) - 1) * (l * a * β * β) :=
      mul_nonneg (by linarith) (by positivity)
    have h6 : a * (2 - l * γ) * (((S.card : ℝ) - 1) * (l * β))
        - ((S.card : ℝ) - 1) * (l * (a ^ 2 * (β * γ))) = ((S.card : ℝ) - 1) * (l * a * β * β) := by
      have : γ = 2 - β := by linarith
      rw [this, ha]; ring
    constructor <;> linarith
  obtain ⟨sP, sP'⟩ := side (C.filter fun v => G.Adj p v) b c (fun v => x v - a * b) hb0 hc0 hbc
    (by
      have := excess G hx hp (C.filter fun v => G.Adj p v) (by simp)
      rw [← hb, ← ha] at this; exact this)
    (fun v hv => hRP v (mem_filter.1 hv).1 (mem_filter.1 hv).2)
  obtain ⟨sM, sM'⟩ := side (C.filter fun v => G.Adj q v) c b (fun v => -x v - a * c) hc0 hb0 (by linarith)
    (by
      have := excess G hneg hqneg (C.filter fun v => G.Adj q v) (by simp)
      simp only [Pi.neg_apply] at this
      rw [← hc, ← ha] at this; exact this)
    (fun v hv => by
      have := hRM v (mem_filter.1 hv).1 (mem_filter.1 hv).2
      rwa [mul_comm c b])
  have sO : 2 * a ^ 2 * ((C.filter fun v => ¬ N v).card : ℝ) ≤ ∑ v ∈ C.filter (fun v => ¬ N v), R v := by
    have := card_nsmul_le_sum (C.filter fun v => ¬ N v) R (2 * a ^ 2)
      (fun v hv => hRO v (mem_filter.1 hv).1 (mem_filter.1 hv).2)
    rw [nsmul_eq_mul] at this; linarith
  have sD : -(l * (a * b * c)) * (Cᶜ.card : ℝ) ≤ ∑ v ∈ Cᶜ, R v := by
    have := card_nsmul_le_sum Cᶜ R _ (fun v _ => hRD v)
    rw [nsmul_eq_mul] at this; linarith
  have split : ∀ f : V → ℝ, ∑ v ∈ C, f v = ∑ v ∈ C.filter (fun v => G.Adj p v), f v
      + ∑ v ∈ C.filter (fun v => G.Adj q v), f v + ∑ v ∈ C.filter (fun v => ¬ N v), f v := by
    intro f
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj p v
    · simp [N, h1, hpne v h1]
    · by_cases h2 : G.Adj q v <;> simp [N, h1, h2]
  have hcard := split fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  have htot := split R
  have hall := sum_add_sum_compl C R
  rw [hR] at hall
  rw [mul_comm c b] at sM sM'
  have hfin : 2 * a ^ 2 * (C.card : ℝ) ≤ l * (a * (b * c)) * (Cᶜ.card : ℝ) + 2 * (l * (a ^ 2 * (b * c))) := by
    rw [hcard]; linarith
  have hfin2 : 2 * a * ((C.card : ℝ) * a) ≤ 2 * a * (l * (b * c) * ((Cᶜ.card : ℝ) / 2 + a)) := by
    linarith
  have hfin3 := le_of_mul_le_mul_left hfin2 (by linarith)
  have hnn : 0 ≤ l * ((Cᶜ.card : ℝ) / 2 + a) := by positivity
  rw [← ha]
  refine ⟨by nlinarith, fun hl heq => ?_⟩
  -- the equality case
  have hK : 0 < l * ((Cᶜ.card : ℝ) / 2 + a) := by positivity
  have hbceq : b * c = 1 := by
    refine le_antisymm hbc1 ?_
    by_contra h
    push Not at h
    nlinarith only [mul_pos (sub_pos.2 h) hK, hfin3, heq]
  have hb1 : b = 1 := by
    have : (b - 1) ^ 2 = 0 := by
      have : c = 2 - b := by linarith
      rw [this] at hbceq; linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  have hc1 : c = 1 := by linarith
  have hm0 : m = 0 := by simp only [m]; rw [hb1, hc1]; ring
  have heq2 : 2 * a ^ 2 * (C.card : ℝ) = l * a * (Cᶜ.card : ℝ) + 2 * (l * a ^ 2) := by
    linear_combination 2 * a * heq
  rw [hcard] at heq2
  simp only [hb1, hc1, mul_one] at sP sP' sM sM' sD
  have eD : ∑ v ∈ Cᶜ, (R v + l * a) = 0 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]; linarith
  have eO : ∑ v ∈ C.filter (fun v => ¬ N v), (R v - 2 * a ^ 2) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; linarith
  have eP : ∑ v ∈ C.filter (fun v => G.Adj p v), R v
      = 2 * a ^ 2 * ((C.filter fun v => G.Adj p v).card : ℝ) - l * a ^ 2 := by linarith
  have eM : ∑ v ∈ C.filter (fun v => G.Adj q v), R v
      = 2 * a ^ 2 * ((C.filter fun v => G.Adj q v).card : ℝ) - l * a ^ 2 := by linarith
  have hla : 0 < l * a := mul_pos hl ha0
  have hla2 : 0 < l * a ^ 2 := by positivity
  have one : ∀ S : Finset V, ∑ v ∈ S, R v = 2 * a ^ 2 * (S.card : ℝ) - l * a ^ 2 →
      2 * a ^ 2 * (S.card : ℝ) - l * a ^ 2 + ((S.card : ℝ) - 1) * (l * a) ≤ ∑ v ∈ S, R v →
      ∃ u, S = {u} ∧ R u = 2 * a ^ 2 - l * a ^ 2 := by
    intro S h1 h2
    have hS1 : S.card = 1 := by
      apply le_antisymm
      · have : ((S.card : ℝ) - 1) * (l * a) ≤ 0 := by linarith
        have : (S.card : ℝ) - 1 ≤ 0 := by
          by_contra h; push Not at h; linarith [mul_pos h hla]
        exact_mod_cast (by linarith : (S.card : ℝ) ≤ 1)
      · rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
        rintro rfl
        simp at h1; rcases h1 with h1 | h1 <;> linarith
    obtain ⟨u, rfl⟩ := card_eq_one.1 hS1
    exact ⟨u, rfl, by simpa using h1⟩
  obtain ⟨u, hu, hRu⟩ := one _ eP sP'
  obtain ⟨w, hw, hRw⟩ := one _ eM sM'
  have huC : u ∈ C ∧ G.Adj p u := mem_filter.1 (hu ▸ mem_singleton_self u)
  have hwC : w ∈ C ∧ G.Adj q w := mem_filter.1 (hw ▸ mem_singleton_self w)
  have xu : x u = a := by
    have h1 := hRP u huC.1 huC.2
    have h2 := hP u huC.2
    rw [hRu] at h1
    simp only [hb1, hc1, mul_one] at h1 h2
    have h3 : 0 < a * (2 - l) := mul_pos ha0 (by linarith)
    refine le_antisymm ?_ h2
    by_contra h
    push Not at h
    linarith only [mul_pos h3 (sub_pos.2 h), h1]
  have xw : x w = -a := by
    have h1 := hRM w hwC.1 hwC.2
    have h2 := hM w hwC.2
    rw [hRw] at h1
    simp only [hb1, hc1, mul_one] at h1 h2
    have h3 : 0 < a * (2 - l) := mul_pos ha0 (by linarith)
    refine le_antisymm h2 ?_
    by_contra h
    push Not at h
    linarith only [mul_pos h3 (sub_pos.2 h), h1]
  have xO : ∀ v ∈ C, ¬ N v → x v = 0 ∧ F v = 2 * a ^ 2 := by
    intro v hv hN
    have h := (sum_eq_zero_iff_of_nonneg (fun v hv => by
      linarith [hRO v (mem_filter.1 hv).1 (mem_filter.1 hv).2])).1 eO v (mem_filter.2 ⟨hv, hN⟩)
    obtain ⟨e, h0, h1, h2⟩ := hRO' v hv hN
    have hxv := h2 hb1 hc1 (by linarith)
    refine ⟨hxv, ?_⟩
    simp only [R, hxv] at h; linarith
  simp only [hb1, hc1, mul_one, sub_self, mul_zero, sub_zero] at hphi hxb hxc gle gge hP hM g1 g2 g3
  have xD : ∀ v ∉ C, F v = 0 ∧ ((x v = 1 ∧ g v = a) ∨ (x v = -1 ∧ g v = -a)) := by
    intro v hv
    have h := (sum_eq_zero_iff_of_nonneg (fun v _ => by
      have := hRD v; simp only [hb1, hc1, mul_one] at this; linarith)).1 eD v (mem_compl.2 hv)
    simp only [R, hb1, hc1, sub_self, mul_zero, sub_zero] at h
    have h1 := hF0 v
    have h2 := mul_le_mul_of_nonneg_left (hphi v) hl0
    have h3 : F v = 0 := by linarith
    have h4 : x v * g v = a := by
      have : l * (x v * g v) = l * a := by linarith
      exact mul_left_cancel₀ hl.ne' this
    refine ⟨h3, ?_⟩
    rcases le_total 0 (x v) with h5 | h5
    · left
      have : x v = 1 := le_antisymm (hxb v) (by nlinarith only [mul_le_mul_of_nonneg_left (gle v) h5, h4, ha0])
      exact ⟨this, by rw [this, one_mul] at h4; exact h4⟩
    · right
      have : x v = -1 := le_antisymm
        (by nlinarith only [mul_le_mul_of_nonneg_left (gge v) (neg_nonneg.2 h5), h4, ha0]) (hxc v)
      exact ⟨this, by rw [this] at h4; linarith⟩
  have sD0 : ∀ v ∉ C, ∀ z, G.Adj v z → s v z = 0 := fun v hv z hz =>
    le_antisymm ((hF1 v z hz).trans (xD v hv).1.le) (hs0 v z)
  have gu : g u = a := by rw [g3 u (by linarith) (by linarith), xu]
  have gw : g w = -a := by rw [g3 w (by linarith) (by linarith), xw]
  -- a vertex outside `C` and a neighbour of a different `g`-value in a known position
  have sne : ∀ v ∉ C, ∀ z, G.Adj v z → (N z ∨ ¬ N v) → g v = g z := by
    intro v hv z hz hN
    have h := sD0 v hv z hz
    have hx0 : x v ≠ 0 := by rcases (xD v hv).2 with h | h <;> rw [h.1] <;> norm_num
    by_contra hne
    have hxne : x v ≠ x z := fun h' => hne (by simp only [hg, h'])
    simp only [s, hm0, sub_zero] at h
    split_ifs at h with h1 h2 h2
    · exact (mul_ne_zero (sub_ne_zero.2 hne) hx0) h
    · tauto
    · exact (mul_ne_zero (sub_ne_zero.2 hxne) (sub_ne_zero.2 hne)) h
    · have := mul_ne_zero (sub_ne_zero.2 hxne) (sub_ne_zero.2 hne)
      exact this (by linarith)
  have ha1 : a < 1 := by linarith
  refine ⟨by linarith, by linarith, u, w, hu, hw, xu, xw, fun v hv hN => (xO v hv hN).1, fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · rcases (xD v hv).2 with h | h
    exacts [Or.inl h.1, Or.inr h.1]
  · intro v hv z hz hvz
    have hgg : g v = g z := by
      by_cases h : N z ∨ ¬ N v
      · exact sne v hv z hvz h
      · push Not at h
        exact (sne z hz v hvz.symm (Or.inl h.2)).symm
    rcases (xD v hv).2 with h | h <;> rcases (xD z hz).2 with h' | h' <;>
      rw [h.1, h'.1] <;> rw [h.2, h'.2] at hgg <;> linarith
  · intro v hv z hz hN hvz
    have h0 := xO z hz hN
    have gz : g z = 0 := by rw [g3 z (by linarith) (by linarith), h0.1]
    have hv' := (xD v hv).2
    by_cases hNv : N v
    · -- `z` would have too much energy
      obtain ⟨y, hy, hyn, hys⟩ : ∃ y, G.Adj z y ∧ y ≠ v ∧ a ^ 2 ≤ s z y := by
        have hN' := not_or.1 hN
        have big : ∀ y, N y → a ≤ x y ∧ g y = a ∨ x y ≤ -a ∧ g y = -a → a ^ 2 ≤ s z y := by
          intro y hy h
          simp only [s]
          rw [ite_eq_right hN, ite_eq_left hy, h0.1, gz]
          rcases h with h | h <;> rw [h.2] <;> nlinarith only [h.1, ha0]
        rcases hv' with h | h
        · rcases hC z hz q with h' | h' | ⟨y, h', h''⟩
          · exact absurd h'.symm (hqv z hz)
          · exact absurd h'.symm hN'.2
          · have := hM y h''.symm
            exact ⟨y, h', by rintro rfl; linarith [h.1],
              big y (Or.inr h''.symm) (Or.inr ⟨this, g2 y this⟩)⟩
        · rcases hC z hz p with h' | h' | ⟨y, h', h''⟩
          · exact absurd h'.symm (hpv z hz)
          · exact absurd h'.symm hN'.1
          · have := hP y h''.symm
            exact ⟨y, h', by rintro rfl; linarith [h.1],
              big y (Or.inl h''.symm) (Or.inl ⟨this, g1 y this⟩)⟩
      have h3 := hF2 z v y hyn.symm hvz.symm hy
      have h4 : s z v = a := by
        simp only [s]
        rw [ite_eq_right hN, ite_eq_left hNv, h0.1, gz]
        rcases hv' with h | h <;> rw [h.1, h.2] <;> ring
      rw [h0.2, h4] at h3
      nlinarith only [h3, hys, ha0, ha1]
    · have := sne v hv z hvz (Or.inr hNv)
      rcases hv' with h | h <;> rw [h.2, gz] at this <;> linarith
  · intro v hv hvu
    have := sne v hv u hvu (Or.inl (Or.inl huC.2))
    rcases (xD v hv).2 with h | h
    · exact h.1
    · rw [h.2, gu] at this; linarith
  · intro v hv hvw
    have := sne v hv w hvw (Or.inl (Or.inr hwC.2))
    rcases (xD v hv).2 with h | h
    · rw [h.2, gw] at this; linarith
    · exact h.1

/-- `D(G)`: the vertices `v` for which some vertex is at distance at least 3. The extended distance
is used, so vertices in different components are at infinite distance. -/
def farVertices {V : Type*} (G : SimpleGraph V) : Set V := {v | ∃ x, 3 ≤ G.edist x v}

/-- `f_n(k) = ((n - k + 1) - √((n - k + 1)² - 4 (n - 2k))) / 2`, for real `k`. -/
noncomputable def lowerBound (n : ℕ) (k : ℝ) : ℝ :=
  ((n - k + 1) - √((n - k + 1) ^ 2 - 4 * (n - 2 * k))) / 2

/-- `λ₂(G)`: the second smallest Laplacian eigenvalue, counted with multiplicity.
Mathlib lists the eigenvalues `eigenvalues₀` in decreasing order, so this is entry `|V| - 2`. -/
noncomputable def lambda2 (h : 2 ≤ Fintype.card V) : ℝ :=
  (G.posSemidef_lapMatrix ℝ).isHermitian.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩

/-- `D(G)` is the set of vertices of eccentricity at least 3. -/
theorem farVertices_eq_eccent {V : Type*} [Finite V] (G : SimpleGraph V) :
    farVertices G = {v | 3 ≤ G.eccent v} := by
  ext v
  simp only [farVertices, Set.mem_ofPred_eq]
  have : Nonempty V := ⟨v⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [SimpleGraph.edist_comm] at hx
    exact hx.trans SimpleGraph.edist_le_eccent
  · intro h
    obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite v
    exact ⟨x, by rw [SimpleGraph.edist_comm, hx]; exact h⟩

lemma near_of_not_far {V : Type*} (G : SimpleGraph V) {v : V} (hv : v ∉ farVertices G) (u : V) :
    u = v ∨ G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u := by
  have h : G.edist u v < 3 := by
    by_contra h; exact hv ⟨u, not_lt.1 h⟩
  rw [SimpleGraph.edist_comm] at h
  have hr : G.Reachable v u := by
    rw [← SimpleGraph.edist_ne_top_iff_reachable]; exact (h.trans_le le_top).ne
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
  rw [← hw] at h
  have h' : w.length < 3 := by exact_mod_cast h
  match w, h' with
  | .nil, _ => exact Or.inl rfl
  | .cons a .nil, _ => exact Or.inr (Or.inl a)
  | .cons a (.cons b .nil), _ => exact Or.inr (Or.inr ⟨_, a, b⟩)
  | .cons _ (.cons _ (.cons _ _)), h => simp at h; omega

lemma lap_apply (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ w, (if G.Adj v w then x v - x w else 0) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, ← sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
    sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

lemma lowerBound_le_one {n : ℕ} {k : ℝ} (hk : 0 ≤ k) : lowerBound n k ≤ 1 := by
  have := (le_abs_self _).trans (Real.abs_le_sqrt
    (show ((n : ℝ) - k + 1 - 2) ^ 2 ≤ (n - k + 1) ^ 2 - 4 * (n - 2 * k) by nlinarith))
  unfold lowerBound; linarith

lemma sum_lap (x : V → ℝ) : ∑ v, (G.lapMatrix ℝ *ᵥ x) v = 0 := by
  have h1 : ∑ v, (G.lapMatrix ℝ *ᵥ x) v = (fun _ => (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    simp [dotProduct]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (G.isSymm_lapMatrix (R := ℝ)).eq,
    show G.lapMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = 0 from funext fun v => by
      rw [lap_apply]; simp, zero_dotProduct]

/-- Laplacian eigenvalues are nonnegative. -/
lemma eigenvalue_nonneg {y : V → ℝ} {l : ℝ} (hy : G.lapMatrix ℝ *ᵥ y = l • y) (hne : y ≠ 0) :
    0 ≤ l := by
  have hx : ∀ v, ∑ w, (if G.Adj v w then y v - y w else 0) = l * y v := fun v => by
    rw [← lap_apply, hy]; rfl
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  have hsq : 0 < ∑ v, y v * y v :=
    sum_pos' (fun v _ => mul_self_nonneg _) ⟨z, mem_univ _, mul_self_pos.2 hz⟩
  have h := energy G hx y
  have : 0 ≤ ∑ v, ∑ w, (if G.Adj v w then (y v - y w) * (y v - y w) else 0) :=
    sum_nonneg fun v _ => sum_nonneg fun w _ => by
      split_ifs; exacts [mul_self_nonneg _, le_rfl]
  by_contra hl; push Not at hl
  nlinarith

/-- `core` applied to a rescaled eigenvector, with `C` the complement of `D(G)`. -/
lemma core_scaled {y : V → ℝ} {l : ℝ} (hy : G.lapMatrix ℝ *ᵥ y = l • y) (hsum : ∑ v, y v = 0)
    (hne : y ≠ 0) (hl1 : l < 1) : ∃ (x : V → ℝ) (p q : V) (C : Finset V),
      (∀ v, ∑ w, (if G.Adj v w then x v - x w else 0) = l * x v) ∧ ∑ v, x v = 0 ∧
      (∀ v, x v ≤ x p) ∧ (∀ v, x q ≤ x v) ∧ (∀ v, v ∈ C ↔ v ∉ farVertices G) ∧
      (C.card : ℝ) * (1 - l) ≤ l * ((Cᶜ.card : ℝ) / 2 + (1 - l)) ∧
      (0 < l → (C.card : ℝ) * (1 - l) = l * ((Cᶜ.card : ℝ) / 2 + (1 - l)) →
        Tight G x (1 - l) p q C) := by
  classical
  have hl0 := eigenvalue_nonneg G hy hne
  have hx : ∀ v, ∑ w, (if G.Adj v w then y v - y w else 0) = l * y v := fun v => by
    rw [← lap_apply, hy]; rfl
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  have : Nonempty V := ⟨z⟩
  obtain ⟨p, hp⟩ := Finite.exists_max y
  obtain ⟨q, hq⟩ := Finite.exists_min y
  have hp0 : 0 < y p := by
    by_contra h; push Not at h
    have h0 : ∀ v ∈ univ, y v ≤ 0 := fun v _ => (hp v).trans h
    exact hz ((sum_eq_zero_iff_of_nonpos h0).1 hsum z (mem_univ _))
  have hq0 : y q < 0 := by
    by_contra h; push Not at h
    have h0 : ∀ v ∈ univ, 0 ≤ y v := fun v _ => h.trans (hq v)
    exact hz ((sum_eq_zero_iff_of_nonneg h0).1 hsum z (mem_univ _))
  have hd : 0 < y p - y q := by linarith
  have ht : 0 < 2 / (y p - y q) := by positivity
  set t := 2 / (y p - y q) with htdef
  let C : Finset V := univ.filter fun v => v ∉ farVertices G
  have hx' : ∀ v, ∑ w, (if G.Adj v w then t * y v - t * y w else 0) = l * (t * y v) := by
    intro v
    have := congrArg (t * ·) (hx v)
    simp only [mul_sum] at this
    rw [show l * (t * y v) = t * (l * y v) by ring, ← this]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hs' : ∑ v, t * y v = 0 := by rw [← mul_sum, hsum, mul_zero]
  have hp' : ∀ v, t * y v ≤ t * y p := fun v => mul_le_mul_of_nonneg_left (hp v) ht.le
  have hq' : ∀ v, t * y q ≤ t * y v := fun v => mul_le_mul_of_nonneg_left (hq v) ht.le
  exact ⟨fun v => t * y v, p, q, C, hx', hs', hp', hq', by simp [C],
    core G (x := fun v => t * y v) hx' hs' hl0 hl1 hp' hq'
      (by rw [← mul_sub, htdef]; field_simp)
      (mul_pos ht hp0) (mul_neg_of_pos_of_neg ht hq0) C
      (fun v hv u => near_of_not_far G (mem_filter.1 hv).2 u)⟩

omit [DecidableRel G.Adj] in
lemma card_far {C : Finset V} (hC : ∀ v, v ∈ C ↔ v ∉ farVertices G) :
    (Cᶜ.card : ℝ) = (farVertices G).ncard ∧
      (C.card : ℝ) + (farVertices G).ncard = Fintype.card V := by
  have hD : (Cᶜ.card : ℝ) = (farVertices G).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 2
    ext v; simp [hC]
  exact ⟨hD, by rw [← hD]; exact_mod_cast card_add_card_compl C⟩

/-- The bound for an eigenvalue with an eigenvector whose entries sum to zero. -/
theorem le_eigenvalue {y : V → ℝ} {l : ℝ} (hy : G.lapMatrix ℝ *ᵥ y = l • y) (hsum : ∑ v, y v = 0)
    (hne : y ≠ 0) :
    lowerBound (Fintype.card V) ((farVertices G).ncard / 2) ≤ l := by
  by_cases hl1 : 1 ≤ l
  · exact (lowerBound_le_one (by positivity)).trans hl1
  push Not at hl1
  obtain ⟨x, p, q, C, -, -, -, -, hC, key, -⟩ := core_scaled G hy hsum hne hl1
  obtain ⟨hD, hn⟩ := card_far G hC
  rw [hD] at key
  have := (le_abs_self _).trans (Real.abs_le_sqrt
    (show ((Fintype.card V : ℝ) - (farVertices G).ncard / 2 + 1 - 2 * l) ^ 2
      ≤ (Fintype.card V - (farVertices G).ncard / 2 + 1) ^ 2
        - 4 * (Fintype.card V - 2 * ((farVertices G).ncard / 2)) by
      rw [← hn]; nlinarith))
  unfold lowerBound; linarith

/-- An eigenvector for `λ₂` whose entries sum to zero. -/
theorem exists_eigenvector (h : 2 ≤ Fintype.card V) : ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧
    G.lapMatrix ℝ *ᵥ y = lambda2 G h • y := by
  have hA := (G.posSemidef_lapMatrix ℝ).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) (α := Fin _) (β := V)
  let j1 : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let j2 : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have ev : ∀ j, hA.eigenvalues (e j) = hA.eigenvalues₀ j := fun j => by
    simp [Matrix.IsHermitian.eigenvalues, e]
  let u1 : V → ℝ := ⇑(hA.eigenvectorBasis (e j1))
  let u2 : V → ℝ := ⇑(hA.eigenvectorBasis (e j2))
  have hj : e j1 ≠ e j2 := fun h' => by
    have := congrArg Fin.val (e.injective h'); simp only [j1, j2] at this; omega
  have ip : ∀ i j, (⇑(hA.eigenvectorBasis i) : V → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis j)
      = if i = j then 1 else 0 := fun i j => by
    have := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h11 : u1 ⬝ᵥ u1 = 1 := by simp only [u1, ip, ite_true]
  have h22 : u2 ⬝ᵥ u2 = 1 := by simp only [u2, ip, ite_true]
  have h12 : u1 ⬝ᵥ u2 = 0 := by simp only [u1, u2, ip, hj, ite_false]
  have h21 : u2 ⬝ᵥ u1 = 0 := by rw [dotProduct_comm, h12]
  have L1 : G.lapMatrix ℝ *ᵥ u1 = lambda2 G h • u1 := by
    have := hA.mulVec_eigenvectorBasis (e j1)
    rw [ev] at this; exact this
  have L2 : G.lapMatrix ℝ *ᵥ u2 = hA.eigenvalues₀ j2 • u2 := by
    have := hA.mulVec_eigenvectorBasis (e j2)
    rw [ev] at this; exact this
  have hle : hA.eigenvalues₀ j2 ≤ lambda2 G h :=
    hA.eigenvalues₀_antitone (show j1 ≤ j2 from Fin.mk_le_mk.2 (by omega))
  have hu1 : u1 ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at h11; exact zero_ne_one h11
  have hu2 : u2 ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at h22; exact zero_ne_one h22
  by_cases h0 : ∑ v, u1 v = 0
  · exact ⟨u1, hu1, h0, L1⟩
  · -- then `λ₂ = 0`, and a combination of `u1` and `u2` works
    have hz : lambda2 G h = 0 := by
      have hs := congrArg (fun u : V → ℝ => ∑ v, u v) L1
      simp only [sum_lap, Pi.smul_apply, smul_eq_mul, ← mul_sum] at hs
      exact (mul_eq_zero.1 hs.symm).resolve_right h0
    have hz2 : hA.eigenvalues₀ j2 = 0 := le_antisymm (hle.trans hz.le) (eigenvalue_nonneg G L2 hu2)
    refine ⟨(∑ v, u2 v) • u1 - (∑ v, u1 v) • u2, ?_, ?_, ?_⟩
    · intro hy
      have := congrArg (fun y => u2 ⬝ᵥ y) hy
      simp only [dotProduct_sub, dotProduct_smul, h21, h22, smul_eq_mul, dotProduct_zero] at this
      exact h0 (by linarith)
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]; ring
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, L1, L2, hz, hz2]; simp

/-- `λ₂` is at most any eigenvalue having an eigenvector whose entries sum to zero. -/
theorem lambda2_le (h : 2 ≤ Fintype.card V) {y : V → ℝ} {t : ℝ}
    (hy : G.lapMatrix ℝ *ᵥ y = t • y) (hsum : ∑ v, y v = 0) (hne : y ≠ 0) : lambda2 G h ≤ t := by
  have ht := eigenvalue_nonneg G hy hne
  have hA := (G.posSemidef_lapMatrix ℝ).isHermitian
  by_contra hlt
  push Not at hlt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) (α := Fin _) (β := V)
  let j2 : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have big : ∀ i, i ≠ e j2 → lambda2 G h ≤ hA.eigenvalues i := by
    intro i hi
    have hi' : e.symm i ≠ j2 := fun h' => hi (by rw [← h', Equiv.apply_symm_apply])
    have hlt : (e.symm i).val ≠ Fintype.card V - 1 := fun h' => hi' (Fin.ext h')
    exact hA.eigenvalues₀_antitone (show e.symm i ≤ ⟨Fintype.card V - 2, by omega⟩ from
      Fin.le_def.2 (show (e.symm i).val ≤ Fintype.card V - 2 by
        have := (e.symm i).isLt; omega))
  -- an eigenvector for a smaller eigenvalue is orthogonal to all but one basis vector
  have orth : ∀ (z : V → ℝ) (r : ℝ), G.lapMatrix ℝ *ᵥ z = r • z → r < lambda2 G h →
      ∀ i, i ≠ e j2 → z ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 0 := by
    intro z r hz hr i hi
    have h1 : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis i))
        = (G.lapMatrix ℝ *ᵥ z) ⬝ᵥ ⇑(hA.eigenvectorBasis i) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G.isSymm_lapMatrix (R := ℝ)).eq]
    rw [hA.mulVec_eigenvectorBasis, hz, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 : hA.eigenvalues i - r ≠ 0 := by have := big i hi; intro h'; linarith
    exact (mul_eq_zero.1 (show (hA.eigenvalues i - r) *
      (z ⬝ᵥ ⇑(hA.eigenvectorBasis i)) = 0 by linarith)).resolve_left h2
  have pars : ∀ y z : V → ℝ, (∀ i, i ≠ e j2 → z ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 0) →
      y ⬝ᵥ z = (y ⬝ᵥ ⇑(hA.eigenvectorBasis (e j2))) * (z ⬝ᵥ ⇑(hA.eigenvectorBasis (e j2))) := by
    intro y z hz
    have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [sum_eq_single (e j2) (fun i _ hi => by rw [hz i hi, mul_zero]) (by simp)] at this
    rw [dotProduct_comm y z, ← this, dotProduct_comm y]
  have o1 := orth y t hy hlt
  have L0 : G.lapMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = (0 : ℝ) • fun _ => (1 : ℝ) := by
    ext v; rw [lap_apply]; simp
  have o2 := orth _ 0 L0 (ht.trans_lt hlt)
  have e1 := pars y (fun _ => 1) o2
  have e0 : y ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by simpa [dotProduct] using hsum
  rw [e0] at e1
  rcases mul_eq_zero.1 e1.symm with h0 | h0
  · have := pars y y o1
    rw [h0, zero_mul] at this
    exact hne (dotProduct_self_eq_zero.1 this)
  · have := pars (fun _ => 1) (fun _ => 1) o2
    rw [h0, zero_mul] at this
    have := dotProduct_self_eq_zero.1 this
    obtain ⟨z, -⟩ := Function.ne_iff.1 hne
    exact one_ne_zero (congrFun this z)

/-- The bound as an inequality of quadratic forms, on vectors whose entries sum to zero. -/
theorem quadratic_bound (x : V → ℝ) (hsum : ∑ v, x v = 0) :
    lowerBound (Fintype.card V) ((farVertices G).ncard / 2) * (x ⬝ᵥ x)
      ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  set f := lowerBound (Fintype.card V) ((farVertices G).ncard / 2) with hf
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have hJ : ∀ (z : V → ℝ) v, (J *ᵥ z) v = ∑ w, z w := fun z v => by
    simp [J, Matrix.mulVec, dotProduct]
  let M : Matrix V V ℝ := G.lapMatrix ℝ + J - f • (1 : Matrix V V ℝ)
  have hM : M.IsHermitian := by
    refine ((G.posSemidef_lapMatrix ℝ).isHermitian.add ?_).sub ?_
    · ext i j; simp [J]
    · ext i j; simp [Matrix.one_apply, eq_comm]
  have hMz : ∀ z : V → ℝ, M *ᵥ z = G.lapMatrix ℝ *ᵥ z + J *ᵥ z - f • z := fun z => by
    simp [M, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hpsd : M.PosSemidef := by
    rw [hM.posSemidef_iff_eigenvalues_nonneg]
    intro i
    set z : V → ℝ := ⇑(hM.eigenvectorBasis i) with hzdef
    have hz : M *ᵥ z = hM.eigenvalues i • z := hM.mulVec_eigenvectorBasis i
    have hz0 : z ≠ 0 := by
      intro h
      apply hM.eigenvectorBasis.orthonormal.ne_zero i
      ext v; exact congrFun h v
    set ν := hM.eigenvalues i
    rw [hMz] at hz
    have hL : G.lapMatrix ℝ *ᵥ z + J *ᵥ z = (ν + f) • z := by
      rw [add_smul, ← hz]; abel
    have hs := congrArg (fun u : V → ℝ => ∑ v, u v) hL
    simp only [Pi.add_apply, sum_add_distrib, sum_lap, hJ, Pi.smul_apply, smul_eq_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, zero_add] at hs
    by_cases h0 : ∑ v, z v = 0
    · have hJ0 : J *ᵥ z = 0 := funext fun v => by rw [hJ, h0]; rfl
      rw [hJ0, add_zero] at hL
      have := le_eigenvalue G hL h0 hz0
      change (0 : ℝ) ≤ ν
      linarith
    · have h1 := mul_right_cancel₀ h0 hs
      have h2 : f ≤ 1 := lowerBound_le_one (by positivity)
      have h3 : (1 : ℝ) ≤ Fintype.card V := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
      change (0 : ℝ) ≤ ν
      linarith
  have h := hpsd.dotProduct_mulVec_nonneg x
  have hJ0 : J *ᵥ x = 0 := funext fun v => by rw [hJ, hsum]; rfl
  rw [star_trivial, hMz, hJ0, add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- **Conjecture 1 of Barrett, Evans, Hall and Kempton (arXiv:2201.04225).**
For a graph `G` on `n ≥ 2` vertices with `k = |D(G)| / 2`, a real number that may be a
half-integer, `λ₂(G) ≥ ((n - k + 1) - √((n - k + 1)² - 4 (n - 2k))) / 2`. -/
theorem algebraic_connectivity_bound (h : 2 ≤ Fintype.card V) :
    lambda2 G h ≥ lowerBound (Fintype.card V) (((farVertices G).ncard : ℝ) / 2) := by
  obtain ⟨y, hne, hsum, hy⟩ := exists_eigenvector G h
  exact le_eigenvalue G hy hsum hne

/-- The algebraic connectivity as a smallest Rayleigh quotient, following the definition used for
this conjecture in google-deepmind/formal-conjectures. -/
noncomputable def algebraicConnectivity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
    r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2}

/-- The same conjecture in the form stated in google-deepmind/formal-conjectures. -/
theorem rayleigh_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    lowerBound n (({v | 3 ≤ G.eccent v} : Set (Fin n)).ncard / 2 : ℝ)
      ≤ algebraicConnectivity G := by
  rw [← farVertices_eq_eccent]
  refine le_csInf ?_ ?_
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    refine ⟨_, Pi.single i 1 - Pi.single j 1, ?_, ?_, rfl⟩
    · intro h
      have := congrFun h i
      simp [hij] at this
    · simp
  · rintro r ⟨x, hx, hs, rfl⟩
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ v, x v ^ 2 :=
      sum_pos' (fun v _ => sq_nonneg _) ⟨z, mem_univ _, by have : x z ≠ 0 := hz; positivity⟩
    rw [le_div_iff₀ hpos]
    have h := quadratic_bound G x hs
    have hq := SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) G x
    rw [Matrix.toLinearMap₂'_apply'] at hq
    rw [hq, Fintype.card_fin] at h
    have e : x ⬝ᵥ x = ∑ v, x v ^ 2 := by simp [dotProduct, sq]
    rw [e] at h
    linarith

/-- The graphs attaining the bound: adjacent vertices `a` and `b`, and nonempty sets `A` and `B` of
equal size, such that `a` is adjacent to everything outside `B`, `b` is adjacent to everything
outside `A`, vertices of `A` have neighbours only in `A ∪ {a}`, and vertices of `B` have neighbours
only in `B ∪ {b}`. Edges inside `A`, inside `B`, and among the remaining vertices are arbitrary. -/
def Extremal (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (A B : Finset V), A.Nonempty ∧ A.card = B.card ∧ Disjoint A B ∧
    a ≠ b ∧ a ∉ A ∧ a ∉ B ∧ b ∉ A ∧ b ∉ B ∧
    (∀ v, v ≠ a → (G.Adj a v ↔ v ∉ B)) ∧ (∀ v, v ≠ b → (G.Adj b v ↔ v ∉ A)) ∧
    (∀ u ∈ A, ∀ v, G.Adj u v → v = a ∨ v ∈ A) ∧ (∀ u ∈ B, ∀ v, G.Adj u v → v = b ∨ v ∈ B)

/-- `λ₂ > 0` for a connected graph. -/
lemma lambda2_pos (hG : G.Connected) (h : 2 ≤ Fintype.card V) : 0 < lambda2 G h := by
  obtain ⟨y, hne, hsum, hy⟩ := exists_eigenvector G h
  refine lt_of_le_of_ne (eigenvalue_nonneg G hy hne) fun h0 => hne ?_
  rw [← h0, zero_smul] at hy
  have hc := G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.1 hy
  ext v
  have : ∑ w, y w = Fintype.card V * y v := by
    rw [sum_congr rfl fun w _ => hc w v (hG.preconnected w v)]; simp
  rw [hsum] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (by positivity)

/-- A graph attaining the bound has the extremal form. -/
theorem extremal_of_eq (hG : G.Connected) (h : 2 ≤ Fintype.card V) (hD : (farVertices G).Nonempty)
    (heq : lambda2 G h = lowerBound (Fintype.card V) (((farVertices G).ncard : ℝ) / 2)) :
    Extremal G := by
  classical
  have hl := lambda2_pos G hG h
  obtain ⟨y, hne, hsum, hy⟩ := exists_eigenvector G h
  set l := lambda2 G h with hldef
  have hk : 0 < ((farVertices G).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 hD
  -- `l` is a root of the quadratic
  have hnk : ((farVertices G).ncard : ℝ) ≤ Fintype.card V := by
    have := Set.ncard_le_ncard (Set.subset_univ (farVertices G))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set k : ℝ := ((farVertices G).ncard : ℝ) / 2 with hkdef
  have hroot : l ^ 2 - (n - k + 1) * l + (n - 2 * k) = 0 := by
    have hs := Real.sq_sqrt (show 0 ≤ (n - k + 1) ^ 2 - 4 * (n - 2 * k) by
      nlinarith [sq_nonneg (n - k - 1)])
    have h2 : √((n - k + 1) ^ 2 - 4 * (n - 2 * k)) = n - k + 1 - 2 * l := by
      rw [heq]; unfold lowerBound; ring
    rw [h2] at hs; linarith
  have hl1 : l < 1 := by
    refine lt_of_le_of_ne (by rw [heq]; exact lowerBound_le_one (by positivity)) fun h1 => ?_
    rw [h1] at hroot; linarith
  obtain ⟨x, p, q, C, hx, hs, hp, hq, hC, -, ht⟩ := core_scaled G hy hsum hne hl1
  obtain ⟨hcD, hcn⟩ := card_far G hC
  obtain ⟨-, ha1, u, w, hu, hw, xu, xw, xO, xD, eDD, eDO, eDu, eDw⟩ := ht hl (by
    rw [hcD]
    have : (C.card : ℝ) = n - 2 * k := by rw [hkdef, hn, ← hcn]; ring
    rw [this, ← hkdef]; linarith)
  have ha0 : 0 < 1 - l := by linarith
  have near : ∀ v ∈ C, ∀ z, z = v ∨ G.Adj v z ∨ ∃ r, G.Adj v r ∧ G.Adj r z := fun v hv z =>
    near_of_not_far G ((hC v).1 hv) z
  have huC : u ∈ C ∧ G.Adj p u := mem_filter.1 (hu ▸ mem_singleton_self u)
  have hwC : w ∈ C ∧ G.Adj q w := mem_filter.1 (hw ▸ mem_singleton_self w)
  have hP : ∀ v ∈ C, G.Adj p v → v = u := fun v hv h' =>
    mem_singleton.1 (hu ▸ mem_filter.2 ⟨hv, h'⟩)
  have hQ : ∀ v ∈ C, G.Adj q v → v = w := fun v hv h' =>
    mem_singleton.1 (hw ▸ mem_filter.2 ⟨hv, h'⟩)
  have hne' : u ≠ w := fun h' => by rw [h', xw] at xu; linarith
  have hpu := hp u
  have hqw := hq w
  have huw : G.Adj u w := by
    rcases near u huC.1 q with h' | h' | ⟨z, h', h''⟩
    · rw [h', xu, xw] at hqw; linarith
    · exact absurd (hQ u huC.1 h'.symm) hne'
    · by_cases hz : z ∈ C
      · rwa [hQ z hz h''.symm] at h'
      · exfalso
        have x1 := eDu z hz h'.symm
        have hneg : ∀ v, ∑ w, (if G.Adj v w then (-x) v - (-x) w else 0) = l * (-x) v := by
          intro v
          have := hx v
          simp only [Pi.neg_apply, mul_neg, ← this, ← sum_neg_distrib]
          refine sum_congr rfl fun w _ => ?_
          split_ifs <;> ring
        have := near_max G hneg (p := q) (fun v => by simpa using hq v) {z}
          (by simpa using h''.symm)
        simp only [sum_singleton, Pi.neg_apply, x1] at this
        nlinarith
  have hOu : ∀ v ∈ C, ¬ (G.Adj p v ∨ G.Adj q v) → G.Adj v u ∧ G.Adj v w := by
    intro v hv hN
    have x0 := xO v hv hN
    have hN' := not_or.1 hN
    constructor
    · rcases near v hv p with h' | h' | ⟨z, h', h''⟩
      · rw [h', x0, xu] at hpu; linarith
      · exact absurd h'.symm hN'.1
      · by_cases hz : z ∈ C
        · rwa [hP z hz h''.symm] at h'
        · exact absurd h'.symm (eDO z hz v hv hN)
    · rcases near v hv q with h' | h' | ⟨z, h', h''⟩
      · rw [h', x0, xw] at hqw; linarith
      · exact absurd h'.symm hN'.2
      · by_cases hz : z ∈ C
        · rwa [hQ z hz h''.symm] at h'
        · exact absurd h'.symm (eDO z hz v hv hN)
  have trich : ∀ v ∈ C, v = u ∨ v = w ∨ ¬ (G.Adj p v ∨ G.Adj q v) := by
    intro v hv
    by_cases h1 : G.Adj p v
    · exact Or.inl (hP v hv h1)
    · by_cases h2 : G.Adj q v
      · exact Or.inr (Or.inl (hQ v hv h2))
      · exact Or.inr (Or.inr (not_or.2 ⟨h1, h2⟩))
  have diff : ∀ v ∉ C, ∃ z, G.Adj v z ∧ x v ≠ x z := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have := hx v
    rw [sum_eq_zero fun z _ => by
      split_ifs with h'
      · rw [hcon z h', sub_self]
      · rfl] at this
    rcases xD v hv with h' | h' <;> rw [h'] at this <;> linarith
  have hAu : ∀ v ∉ C, x v = 1 → G.Adj v u := by
    intro v hv h1
    obtain ⟨z, hz, hzx⟩ := diff v hv
    by_cases hzC : z ∈ C
    · rcases trich z hzC with rfl | rfl | h'
      · exact hz
      · have := eDw v hv hz; rw [h1] at this; norm_num at this
      · exact absurd hz (eDO v hv z hzC h')
    · exact absurd (eDD v hv z hzC hz) hzx
  have hBw : ∀ v ∉ C, x v = -1 → G.Adj v w := by
    intro v hv h1
    obtain ⟨z, hz, hzx⟩ := diff v hv
    by_cases hzC : z ∈ C
    · rcases trich z hzC with rfl | rfl | h'
      · have := eDu v hv hz; rw [h1] at this; norm_num at this
      · exact hz
      · exact absurd hz (eDO v hv z hzC h')
    · exact absurd (eDD v hv z hzC hz) hzx
  let A : Finset V := univ.filter fun v => v ∉ C ∧ x v = 1
  let B : Finset V := univ.filter fun v => v ∉ C ∧ x v = -1
  have mA : ∀ v, v ∈ A ↔ v ∉ C ∧ x v = 1 := fun v => by simp [A]
  have mB : ∀ v, v ∈ B ↔ v ∉ C ∧ x v = -1 := fun v => by simp [B]
  have hdis : Disjoint A B := disjoint_left.2 fun v h1 h2 => by
    have := ((mA v).1 h1).2; rw [((mB v).1 h2).2] at this; norm_num at this
  have hxv : ∀ v, x v = (if v = u then 1 - l else 0) + (if v = w then -(1 - l) else 0)
      + (if v ∈ A then 1 else 0) + (if v ∈ B then -1 else 0) := by
    intro v
    by_cases hv : v ∈ C
    · have h1 : v ∉ A := fun h' => ((mA v).1 h').1 hv
      have h2 : v ∉ B := fun h' => ((mB v).1 h').1 hv
      rcases trich v hv with rfl | rfl | h'
      · simp [h1, h2, hne', xu]
      · simp [h1, h2, hne'.symm, xw]
      · have h3 : v ≠ u := fun h'' => h' (Or.inl (h'' ▸ huC.2))
        have h4 : v ≠ w := fun h'' => h' (Or.inr (h'' ▸ hwC.2))
        simp [h1, h2, h3, h4, xO v hv h']
    · have h3 : v ≠ u := fun h'' => hv (h'' ▸ huC.1)
      have h4 : v ≠ w := fun h'' => hv (h'' ▸ hwC.1)
      rcases xD v hv with h' | h'
      · have h1 : v ∈ A := (mA v).2 ⟨hv, h'⟩
        have h2 : v ∉ B := disjoint_left.1 hdis h1
        simp [h1, h2, h3, h4, h']
      · have h2 : v ∈ B := (mB v).2 ⟨hv, h'⟩
        have h1 : v ∉ A := disjoint_right.1 hdis h2
        simp [h1, h2, h3, h4, h']
  have hcard : A.card = B.card := by
    have := hs
    rw [sum_congr rfl fun v _ => hxv v] at this
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, mul_one, mul_neg] at this
    exact_mod_cast (by linarith : (A.card : ℝ) = B.card)
  have hAne : A.Nonempty := by
    obtain ⟨v, hv⟩ := hD
    have hvC : v ∉ C := fun h' => (hC v).1 h' hv
    rcases xD v hvC with h' | h'
    · exact ⟨v, (mA v).2 ⟨hvC, h'⟩⟩
    · exact card_pos.1 (hcard ▸ card_pos.2 ⟨v, (mB v).2 ⟨hvC, h'⟩⟩)
  refine ⟨u, w, A, B, hAne, hcard, hdis, hne', fun h' => ((mA u).1 h').1 huC.1,
    fun h' => ((mB u).1 h').1 huC.1, fun h' => ((mA w).1 h').1 hwC.1,
    fun h' => ((mB w).1 h').1 hwC.1, ?_, ?_, ?_, ?_⟩
  · intro v hvu
    constructor
    · intro h' hB
      obtain ⟨h1, h2⟩ := (mB v).1 hB
      have := eDu v h1 h'.symm; rw [h2] at this; norm_num at this
    · intro hB
      by_cases hv : v ∈ C
      · rcases trich v hv with h' | rfl | h'
        exacts [absurd h' hvu, huw, (hOu v hv h').1.symm]
      · rcases xD v hv with h' | h'
        exacts [(hAu v hv h').symm, absurd ((mB v).2 ⟨hv, h'⟩) hB]
  · intro v hvw
    constructor
    · intro h' hB
      obtain ⟨h1, h2⟩ := (mA v).1 hB
      have := eDw v h1 h'.symm; rw [h2] at this; norm_num at this
    · intro hB
      by_cases hv : v ∈ C
      · rcases trich v hv with rfl | h' | h'
        exacts [huw.symm, absurd h' hvw, (hOu v hv h').2.symm]
      · rcases xD v hv with h' | h'
        exacts [absurd ((mA v).2 ⟨hv, h'⟩) hB, (hBw v hv h').symm]
  · intro v hvA z hz
    obtain ⟨h1, h2⟩ := (mA v).1 hvA
    by_cases hzC : z ∈ C
    · rcases trich z hzC with h' | rfl | h'
      · exact Or.inl h'
      · have := eDw v h1 hz; rw [h2] at this; norm_num at this
      · exact absurd hz (eDO v h1 z hzC h')
    · exact Or.inr ((mA z).2 ⟨hzC, (eDD v h1 z hzC hz) ▸ h2⟩)
  · intro v hvB z hz
    obtain ⟨h1, h2⟩ := (mB v).1 hvB
    by_cases hzC : z ∈ C
    · rcases trich z hzC with rfl | h' | h'
      · have := eDu v h1 hz; rw [h2] at this; norm_num at this
      · exact Or.inl h'
      · exact absurd hz (eDO v h1 z hzC h')
    · exact Or.inr ((mB z).2 ⟨hzC, (eDD v h1 z hzC hz) ▸ h2⟩)

omit [Fintype V] [DecidableRel G.Adj] in
/-- In an extremal graph, `D(G)` is `A ∪ B`. -/
lemma far_extremal {a b : V} {A B : Finset V} (hAne : A.Nonempty) (hcard : A.card = B.card)
    (hdis : Disjoint A B) (hab : a ≠ b) (haA : a ∉ A) (haB : a ∉ B) (hbA : b ∉ A) (hbB : b ∉ B)
    (ha : ∀ v, v ≠ a → (G.Adj a v ↔ v ∉ B)) (hb : ∀ v, v ≠ b → (G.Adj b v ↔ v ∉ A))
    (hA : ∀ u ∈ A, ∀ v, G.Adj u v → v = a ∨ v ∈ A)
    (hB : ∀ u ∈ B, ∀ v, G.Adj u v → v = b ∨ v ∈ B) :
    farVertices G = ((A ∪ B : Finset V) : Set V) := by
  have hBne : B.Nonempty := card_pos.1 (hcard ▸ card_pos.2 hAne)
  have ne : ∀ {v} {S : Finset V} {c}, v ∈ S → c ∉ S → v ≠ c := fun h1 h2 h' => h2 (h' ▸ h1)
  ext v
  rw [mem_coe, mem_union]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hv
    obtain ⟨hvA, hvB⟩ := not_or.1 hv
    rw [SimpleGraph.edist_comm] at hx
    have two : ∀ {y z : V}, G.Adj v y → G.Adj y z → ¬ 3 ≤ G.edist v z := fun h1 h2 h3 => by
      have := h3.trans (SimpleGraph.Walk.edist_le (.cons h1 (.cons h2 .nil)))
      simp at this
      exact absurd this (by decide)
    have oneStep : ∀ {z : V}, G.Adj v z → ¬ 3 ≤ G.edist v z := fun h1 h3 => by
      have := h3.trans (SimpleGraph.Walk.edist_le (.cons h1 .nil))
      simp at this
    have zeroStep : v ≠ x := by
      rintro rfl; simp at hx
    by_cases hva : v = a
    · subst hva
      by_cases hxB : x ∈ B
      · exact two ((ha b hab.symm).2 hbB)
          ((hb x (ne hxB hbB)).2 (disjoint_right.1 hdis hxB)) hx
      · exact oneStep ((ha x zeroStep.symm).2 hxB) hx
    · have hva' : G.Adj v a := ((ha v hva).2 hvB).symm
      by_cases hvb : v = b
      · subst hvb
        by_cases hxA : x ∈ A
        · exact two hva' ((ha x (ne hxA haA)).2 (disjoint_left.1 hdis hxA)) hx
        · exact oneStep ((hb x zeroStep.symm).2 hxA) hx
      · by_cases hxa : x = a
        · subst hxa; exact oneStep hva' hx
        · by_cases hxB : x ∈ B
          · exact two ((hb v hvb).2 hvA).symm
              ((hb x (ne hxB hbB)).2 (disjoint_right.1 hdis hxB)) hx
          · exact two hva' ((ha x hxa).2 hxB) hx
  · intro hv
    by_contra hf
    rcases hv with hv | hv
    · obtain ⟨z, hz⟩ := hBne
      have hzA := disjoint_right.1 hdis hz
      rcases near_of_not_far G hf z with h' | h' | ⟨r, h', h''⟩
      · exact hzA (h' ▸ hv)
      · rcases hA v hv z h' with h1 | h1
        exacts [haB (h1 ▸ hz), hzA h1]
      · rcases hA v hv r h' with rfl | h1
        · exact (ha z h''.ne').1 h'' hz
        · rcases hA r h1 z h'' with h2 | h2
          exacts [haB (h2 ▸ hz), hzA h2]
    · obtain ⟨z, hz⟩ := hAne
      have hzB := disjoint_left.1 hdis hz
      rcases near_of_not_far G hf z with h' | h' | ⟨r, h', h''⟩
      · exact hzB (h' ▸ hv)
      · rcases hB v hv z h' with h1 | h1
        exacts [hbA (h1 ▸ hz), hzB h1]
      · rcases hB v hv r h' with rfl | h1
        · exact (hb z h''.ne').1 h'' hz
        · rcases hB r h1 z h'' with h2 | h2
          exacts [hbA (h2 ▸ hz), hzB h2]

/-- An extremal graph attains the bound. -/
theorem eq_of_extremal (h : 2 ≤ Fintype.card V) (hE : Extremal G) :
    lambda2 G h = lowerBound (Fintype.card V) (((farVertices G).ncard : ℝ) / 2) := by
  refine le_antisymm ?_ (algebraic_connectivity_bound G h)
  obtain ⟨a, b, A, B, hAne, hcard, hdis, hab, haA, haB, hbA, hbB, ha, hb, hA, hB⟩ := hE
  have hfar := far_extremal G hAne hcard hdis hab haA haB hbA hbB ha hb hA hB
  have hk : ((farVertices G).ncard : ℝ) / 2 = A.card := by
    rw [hfar, Set.ncard_coe_finset, card_union_of_disjoint hdis, ← hcard]; push_cast; ring
  rw [hk]
  set t := lowerBound (Fintype.card V) (A.card : ℝ) with htdef
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set k : ℝ := ((A.card : ℕ) : ℝ) with hkdef
  have hcB : (B.card : ℝ) = k := by rw [hkdef, hcard]
  have hnk : 2 * k ≤ n := by
    have := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint hdis, ← hcard] at this
    have : ((A.card + A.card : ℕ) : ℝ) ≤ n := by rw [hn]; exact_mod_cast this
    push_cast at this; linarith
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hroot : t ^ 2 - (n - k + 1) * t + (n - 2 * k) = 0 := by
    have hs := Real.sq_sqrt (show 0 ≤ (n - k + 1) ^ 2 - 4 * (n - 2 * k) by
      nlinarith [sq_nonneg (n - k - 1)])
    have h2 : √((n - k + 1) ^ 2 - 4 * (n - 2 * k)) = n - k + 1 - 2 * t := by
      rw [htdef]; unfold lowerBound; ring
    rw [h2] at hs; linarith
  let y : V → ℝ := fun v => (if v = a then 1 - t else 0) + (if v = b then -(1 - t) else 0)
      + (if v ∈ A then 1 else 0) + (if v ∈ B then -1 else 0)
  have ya : y a = 1 - t := by simp [y, hab, haA, haB]
  have yb : y b = -(1 - t) := by simp [y, hab.symm, hbA, hbB]
  have yA : ∀ v ∈ A, y v = 1 := fun v hv => by
    have h1 : v ≠ a := fun h' => haA (h' ▸ hv)
    have h2 : v ≠ b := fun h' => hbA (h' ▸ hv)
    simp [y, h1, h2, hv, disjoint_left.1 hdis hv]
  have yB : ∀ v ∈ B, y v = -1 := fun v hv => by
    have h1 : v ≠ a := fun h' => haB (h' ▸ hv)
    have h2 : v ≠ b := fun h' => hbB (h' ▸ hv)
    simp [y, h1, h2, hv, disjoint_right.1 hdis hv]
  have yR : ∀ v, v ≠ a → v ≠ b → v ∉ A → v ∉ B → y v = 0 := fun v h1 h2 h3 h4 => by
    simp [y, h1, h2, h3, h4]
  have hsum : ∑ v, y v = 0 := by
    simp only [y, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, mul_one, mul_neg, hcB]
    rw [← hkdef]; ring
  have hne : y ≠ 0 := by
    obtain ⟨z, hz⟩ := hAne
    intro h'
    have := yA z hz
    rw [h'] at this; exact zero_ne_one this
  refine lambda2_le G h (y := y) ?_ hsum hne
  ext v
  rw [lap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hva : v = a
  · subst hva
    have : ∀ w, (if G.Adj v w then y v - y w else 0)
        = (1 - t) - y w - (if w ∈ B then (1 - t) + 1 else 0) := by
      intro w
      by_cases h1 : w = v
      · subst h1; simp [haB, ya]
      · by_cases h2 : w ∈ B
        · rw [ite_eq_right (fun h' => (ha w h1).1 h' h2), ite_eq_left h2, yB w h2]; ring
        · rw [ite_eq_left ((ha w h1).2 h2), ite_eq_right h2, ya]; ring
    rw [sum_congr rfl fun w _ => this w]
    simp only [sum_sub_distrib, hsum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hcB,
      card_univ]
    rw [ya, ← hn]; linarith
  by_cases hvb : v = b
  · subst hvb
    have : ∀ w, (if G.Adj v w then y v - y w else 0)
        = -(1 - t) - y w + (if w ∈ A then (1 - t) + 1 else 0) := by
      intro w
      by_cases h1 : w = v
      · subst h1; simp [hbA, yb]
      · by_cases h2 : w ∈ A
        · rw [ite_eq_right (fun h' => (hb w h1).1 h' h2), ite_eq_left h2, yA w h2]; ring
        · rw [ite_eq_left ((hb w h1).2 h2), ite_eq_right h2, yb]; ring
    rw [sum_congr rfl fun w _ => this w]
    simp only [sum_add_distrib, sum_sub_distrib, hsum, sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul, card_univ]
    rw [yb, ← hn, ← hkdef]; linarith
  by_cases hvA : v ∈ A
  · have : ∀ w, (if G.Adj v w then y v - y w else 0) = if w = a then t else 0 := by
      intro w
      by_cases h1 : w = a
      · subst h1
        rw [ite_eq_left ((ha v hva).2 (disjoint_left.1 hdis hvA)).symm, ite_eq_left rfl, ya,
          yA v hvA]; ring
      · rw [ite_eq_right h1]
        split_ifs with h2
        · rw [yA v hvA, yA w ((hA v hvA w h2).resolve_left h1), sub_self]
        · rfl
    rw [sum_congr rfl fun w _ => this w, yA v hvA]; simp
  by_cases hvB : v ∈ B
  · have : ∀ w, (if G.Adj v w then y v - y w else 0) = if w = b then -t else 0 := by
      intro w
      by_cases h1 : w = b
      · subst h1
        rw [ite_eq_left ((hb v hvb).2 hvA).symm, ite_eq_left rfl, yb, yB v hvB]; ring
      · rw [ite_eq_right h1]
        split_ifs with h2
        · rw [yB v hvB, yB w ((hB v hvB w h2).resolve_left h1), sub_self]
        · rfl
    rw [sum_congr rfl fun w _ => this w, yB v hvB]; simp
  · have y0 := yR v hva hvb hvA hvB
    have : ∀ w, (if G.Adj v w then y v - y w else 0)
        = (if w = a then -(1 - t) else 0) + (if w = b then 1 - t else 0) := by
      intro w
      rw [y0]
      by_cases h1 : w = a
      · subst h1
        rw [ite_eq_left ((ha v hva).2 hvB).symm, ite_eq_left rfl, ite_eq_right hab, ya]; ring
      by_cases h2 : w = b
      · subst h2
        rw [ite_eq_left ((hb v hvb).2 hvA).symm, ite_eq_right h1, ite_eq_left rfl, yb]; ring
      · rw [ite_eq_right h1, ite_eq_right h2]
        split_ifs with h3
        · have h4 : w ∉ A := fun h' => (hA w h' v h3.symm).elim hva hvA
          have h5 : w ∉ B := fun h' => (hB w h' v h3.symm).elim hvb hvB
          rw [yR w h1 h2 h4 h5]; ring
        · ring
    rw [sum_congr rfl fun w _ => this w, y0]; simp [sum_add_distrib]

/-- **Equality cases.** If `G` is connected and `D(G)` is nonempty, the bound is attained exactly by
the graphs of the form `Extremal`. -/
theorem equality_iff (hG : G.Connected) (h : 2 ≤ Fintype.card V) (hD : (farVertices G).Nonempty) :
    lambda2 G h = lowerBound (Fintype.card V) (((farVertices G).ncard : ℝ) / 2) ↔ Extremal G :=
  ⟨extremal_of_eq G hG h hD, eq_of_extremal G h⟩

end EccBound
