module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
Supporting algebra for the quartic bounds. The upper bound uses a subfield
containing the indicated coordinates of halves. The lower bound uses a
conjugation-stable additive subgroup of a congruence grade. These are explicit
inputs, with the arithmetic and Galois arguments left to the paper.
-/
@[expose] public section
namespace Quartic

section Identities
variable {R : Type*} [CommRing R]

/-- Tangency at the half whose x-coordinate is a + r*s. -/
theorem tangent (a b c r s X : R) (hr : r^2 = a-b) (hs : s^2 = a-c) :
    ((r+s)*(X-a))^2 - (X-a)*(X-b)*(X-c) =
      -(X-a)*(X-(a+r*s))^2 := by
  have hb : b = a-r^2 := by linear_combination hr
  have hc : c = a-s^2 := by linear_combination hs
  rw [hb, hc]
  ring

/-- Half-x displacements square to the product of two differences. -/
theorem displacement (a b c r s : R) (hr : r^2 = a-b) (hs : s^2 = a-c) :
    (a + r*s - a)^2 = (a-b)*(a-c) := by
  rw [add_sub_cancel_left, mul_pow, hr, hs]

/-- The signed product of three pair sums of a centered quartic. -/
theorem product_sums (a b c d : R) (h : a+b+c+d = 0) :
    (a+b)*(a+c)*(a+d) = a*b*c + a*b*d + a*c*d + b*c*d := by
  linear_combination a^2 * h

theorem distinct_sums_identity (a b c d : R) (h : a+b+c+d = 0) :
    (a+b)^2 - (a+c)^2 = (b-c)*(a-d) := by
  linear_combination (b-c) * h

/-- The root corresponding to z of the second cubic, with t the sum
of the three roots of the first cubic. -/
def twistRoot (t z : R) : R := z * (t-z)

theorem twist_difference (a b c : R) :
    twistRoot (a+b+c) a - twistRoot (a+b+c) b = c*(a-b) := by
  unfold twistRoot
  ring

theorem twist_displacement (a b c : R) :
    (twistRoot (a+b+c) a - twistRoot (a+b+c) b) *
    (twistRoot (a+b+c) a - twistRoot (a+b+c) c) = b*c*((a-b)*(a-c)) := by
  unfold twistRoot
  ring

/-- The cubic in the squared pair sums of a centered quartic. -/
theorem resolvent_polynomial (a b c d X : R) (h : a+b+c+d = 0) :
    let e₂ := a*b + a*c + a*d + b*c + b*d + c*d
    let e₃ := a*b*c + a*b*d + a*c*d + b*c*d
    let e₄ := a*b*c*d
    (X-(a+b)^2)*(X-(a+c)^2)*(X-(a+d)^2) =
      X^3 + 2*e₂*X^2 + (e₂^2-4*e₄)*X - e₃^2 := by
  have hd : d = -(a+b+c) := by linear_combination h
  subst d
  dsimp only
  ring

/-- The coefficients of the second cubic are integral polynomial
expressions in the coefficients of the first. -/
theorem twist_polynomial (a b c X : R) :
    let t := a+b+c
    let s := a*b + a*c + b*c
    let n := a*b*c
    (X-twistRoot t a)*(X-twistRoot t b)*(X-twistRoot t c) =
      X^3 - 2*s*X^2 + (s^2+t*n)*X - n*(s*t-n) := by
  dsimp only [twistRoot]
  ring

end Identities

section Coordinates
variable {F : Type*} [Field F]

theorem distinct_sums (a b c d : F) (h : a+b+c+d = 0)
    (hbc : b ≠ c) (had : a ≠ d) : (a+b)^2 ≠ (a+c)^2 := by
  apply sub_ne_zero.mp
  rw [distinct_sums_identity a b c d h]
  exact mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr had)

theorem distinct_twists (a b c : F) (hab : a ≠ b) (hc : c ≠ 0) :
    twistRoot (a+b+c) a ≠ twistRoot (a+b+c) b := by
  apply sub_ne_zero.mp
  rw [twist_difference]
  exact mul_ne_zero hc (sub_ne_zero.mpr hab)

variable (L : Subfield F)

/-- The root and the x-coordinate of a half of its point of order two. -/
def HalfX (a b c : F) : Prop :=
  a ∈ L ∧ ∃ x ∈ L, (x-a)^2 = (a-b)*(a-c)

/-- The half-x data for the corresponding root of each of the two cubics. -/
def CoordinatePair (a b c : F) : Prop :=
  HalfX L a b c ∧ HalfX L (twistRoot (a+b+c) a)
    (twistRoot (a+b+c) b) (twistRoot (a+b+c) c)

/-- The ratio of two half-x displacements recovers the product of
two square roots, up to a sign which does not affect field membership. -/
theorem product_mem (a u v : F) (hab : a ≠ u^2) (hac : a ≠ v^2)
    (h : CoordinatePair L a (u^2) (v^2)) : u*v ∈ L := by
  obtain ⟨⟨ha,x,hx,hx'⟩,⟨hw,y,hy,hy'⟩⟩ := h
  have hn : (x-a)^2 ≠ 0 := by
    rw [hx']
    exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  let w := twistRoot (a+u^2+v^2) a
  have hr : (u*v)^2 = ((y-w)/(x-a))^2 := by
    rw [div_pow, eq_div_iff hn, hx', mul_pow]
    exact ((hy').trans (twist_displacement a (u^2) (v^2))).symm
  have hm := L.div_mem (L.sub_mem hy hw) (L.sub_mem hx ha)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with hpos | hneg
  · rw [hpos]
    exact hm
  · rw [hneg]
    exact L.neg_mem hm

/-- Data for three nonzero square roots. The three coordinates in each
cubic are indexed cyclically. -/
structure ResolventData (u v w : F) : Prop where
  hu : u ≠ 0
  hv : v ≠ 0
  hw : w ≠ 0
  huv : u^2 ≠ v^2
  hvw : v^2 ≠ w^2
  hwu : w^2 ≠ u^2
  first : CoordinatePair L (u^2) (v^2) (w^2)
  second : CoordinatePair L (v^2) (w^2) (u^2)
  third : CoordinatePair L (w^2) (u^2) (v^2)

/-- In the nonzero case the product of the three square roots is known.
If a zero was replaced by a nonzero square, one square root is known. -/
theorem recover (u v w : F) (h : ResolventData L u v w)
    (hk : u*v*w ∈ L ∨ u ∈ L ∨ v ∈ L ∨ w ∈ L) :
    u ∈ L ∧ v ∈ L ∧ w ∈ L := by
  have hvw := product_mem L _ _ _ h.huv (Ne.symm h.hwu) h.first
  have hwu := product_mem L _ _ _ h.hvw (Ne.symm h.huv) h.second
  have huv := product_mem L _ _ _ h.hwu (Ne.symm h.hvw) h.third
  have hu : u ∈ L := by
    rcases hk with ht | hu | hv | hw
    · rw [mul_assoc] at ht
      simpa only [mul_div_cancel_right₀ _ (mul_ne_zero h.hv h.hw)] using L.div_mem ht hvw
    · exact hu
    · simpa only [mul_div_cancel_right₀ _ h.hv] using L.div_mem huv hv
    · simpa only [mul_div_cancel_left₀ _ h.hw] using L.div_mem hwu hw
  exact ⟨hu, by simpa only [mul_div_cancel_left₀ _ h.hu] using L.div_mem huv hu,
    by simpa only [mul_div_cancel_right₀ _ h.hu] using L.div_mem hwu hu⟩

/-- The original pair sum, with permission to replace a zero by
a known element of the subfield. -/
def Choice (s u : F) : Prop := u = s ∨ (s = 0 ∧ u ∈ L)

theorem undo_choice {s u : F} (h : Choice L s u) (hu : u ∈ L) : s ∈ L := by
  rcases h with e | ⟨e,_⟩
  · exact e ▸ hu
  · rw [e]
    exact L.zero_mem

/-- All four centered roots are in the subfield generated by the indicated
x-coordinates together with the signed cubic coefficient. -/
theorem centered_roots (a b c d u v w : F) (h2 : (2:F) ≠ 0)
    (h : a+b+c+d = 0) (he : a*b*c + a*b*d + a*c*d + b*c*d ∈ L)
    (hu : Choice L (a+b) u) (hv : Choice L (a+c) v) (hw : Choice L (a+d) w)
    (hd : ResolventData L u v w) :
    a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L := by
  have hk : u*v*w ∈ L ∨ u ∈ L ∨ v ∈ L ∨ w ∈ L := by
    rcases hu with eu | ⟨_,hu⟩
    · rcases hv with ev | ⟨_,hv⟩
      · rcases hw with ew | ⟨_,hw⟩
        · left
          rw [eu, ev, ew, product_sums a b c d h]
          exact he
        · exact .inr (.inr (.inr hw))
      · exact .inr (.inr (.inl hv))
    · exact .inr (.inl hu)
  obtain ⟨h1,h2',h3⟩ := recover L u v w hd hk
  have hs := undo_choice L hu h1
  have ht := undo_choice L hv h2'
  have hr := undo_choice L hw h3
  have ha : a ∈ L := by
    have ht' : (2:F) ∈ L := by
      rw [one_add_one_eq_two.symm]
      exact L.add_mem L.one_mem L.one_mem
    have ea : a = ((a+b)+(a+c)+(a+d))/2 := by
      rw [eq_div_iff h2]
      linear_combination -h
    rw [ea]
    exact L.div_mem (L.add_mem (L.add_mem hs ht) hr) ht'
  exact ⟨ha, by simpa only [add_sub_cancel_left] using L.sub_mem hs ha,
    by simpa only [add_sub_cancel_left] using L.sub_mem ht ha,
    by simpa only [add_sub_cancel_left] using L.sub_mem hr ha⟩

end Coordinates

section Grade

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)
def upper : Mat := !![0,1;0,0]
def lower : Mat := !![0,0;1,0]
def swap : Mat := !![0,1;1,0]
def shear : Mat := !![1,0;1,1]

/-- The three conjugates of the elementary upper triangular nilpotent
span all trace-zero matrices over the field of two elements. -/
theorem grade_span (K : AddSubgroup Mat)
    (horbit : ∀ P Q : Mat, P*Q = 1 → P*upper*Q ∈ K)
    (Z : Mat) (hz : Z.trace = 0) : Z ∈ K := by
  have hu : upper ∈ K := by simpa using horbit 1 1 (one_mul _)
  have hs : swap * swap = 1 := by decide
  have hl : lower ∈ K := by
    have e : swap * upper * swap = lower := by decide
    rw [← e]
    exact horbit _ _ hs
  have hj : shear * shear = 1 := by decide
  have hid : (1 : Mat) ∈ K := by
    have e : shear * upper * shear + upper + lower = 1 := by decide
    rw [← e]
    exact K.add_mem (K.add_mem (horbit _ _ hj) hu) hl
  have scale : ∀ a : ZMod 2, ∀ X ∈ K, a • X ∈ K := by
    intro a X h
    have binary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases binary a with e | e <;> simp [e,h]
  simp [Matrix.trace, Fin.sum_univ_two] at hz
  have hd : Z 0 0 = Z 1 1 := by
    simpa only [ZMod.neg_eq_self_mod_two] using add_eq_zero_iff_eq_neg.mp hz
  have he : Z = Z 0 0 • (1 : Mat) + Z 0 1 • upper + Z 1 0 • lower := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper,lower,hd]
  rw [he]
  exact K.add_mem (K.add_mem (scale _ _ hid) (scale _ _ hu)) (scale _ _ hl)

/-- A conjugation difference on a matrix grade has trace zero. -/
theorem grade_difference (P Q X : Mat) (h : Q*P = 1) :
    (P*X*Q-X).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, one_mul, sub_self]

/-- Once a map on a grade kills all the conjugates of the elementary
matrix, equivariance with an operator having no nonzero fixed vector
forces the entire map to vanish. The additive group G parametrizes
the available grade classes. -/
theorem grade_vanish {G V : Type*} [AddGroup G] [AddCommGroup V]
    (grade : G →+ Mat) (f : G →+ V) (σ : V → V)
    (hfix : ∀ v, σ v = v → v = 0)
    (hker : ∀ g, grade g = 0 → f g = 0)
    (horbit : ∀ P Q : Mat, P*Q = 1 → ∃ g, f g = 0 ∧ grade g = P*upper*Q)
    (heq : ∀ g, ∃ g' P Q, Q*P = (1 : Mat) ∧ grade g' = P*grade g*Q ∧ f g' = σ (f g))
    (g : G) : f g = 0 := by
  obtain ⟨g', P, Q, hPQ, hg', he⟩ := heq g
  have hor : ∀ A B : Mat, A*B = 1 → A*upper*B ∈ f.ker.map grade := by
    intro A B hAB
    obtain ⟨x,hfx,hgx⟩ := horbit A B hAB
    exact ⟨x,AddMonoidHom.mem_ker.mpr hfx,hgx⟩
  have hz : (grade (g'-g)).trace = 0 := by
    rw [map_sub, hg']
    exact grade_difference _ _ _ hPQ
  obtain ⟨x,hx,hgx⟩ := grade_span _ hor _ hz
  have hfx : f x = 0 := AddMonoidHom.mem_ker.mp hx
  have hd := hker (x-(g'-g)) (by rw [map_sub, hgx, sub_self])
  rw [map_sub, hfx, map_sub, he, zero_sub, neg_eq_zero, sub_eq_zero] at hd
  exact hfix _ hd

/-- The order-three action permuting the three nonzero elements of V₄. -/
def cycle (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (v.2, v.1 + v.2)

theorem cycle_order : ∀ v, cycle (cycle (cycle v)) = v := by decide

theorem cycle_fixed : ∀ v, cycle v = v → v = 0 := by decide

/-- Powers of a Tate unipotent in an integral matrix ring. -/
def unipotent {R : Type*} [CommRing R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1,c;0,1]

theorem unipotent_pow {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    unipotent c ^ n = unipotent (n*c) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two]
    ring

end Grade

section Local

variable {F : Type*} [Field F] (L : Subfield F)

/-- A half-x displacement square determines its field of definition
independently of the sign of the displacement. -/
theorem halfX_iff {a b c y : F} (ha : a ∈ L) (hy : y^2 = (a-b)*(a-c)) :
    HalfX L a b c ↔ y ∈ L := by
  constructor
  · rintro ⟨_, x, hx, hx'⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hx'.symm) with h | h
    · rw [h]
      exact L.sub_mem hx ha
    · rw [h]
      exact L.neg_mem (L.sub_mem hx ha)
  · intro h
    exact ⟨ha, a+y, L.add_mem ha h, by rw [add_sub_cancel_left, hy]⟩

/-- Write d = b-a, λ = (c-a)/d, so u² = λ and v² = 1-λ.
If i lies in the base field, the three half-x displacements are
d*u, d*v and i*d*u*v, independently up to signs. -/
theorem local_half_x {a b c i u v : F} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hi : i ∈ L) (hi' : i^2 = -1) (hd : b-a ≠ 0)
    (hu : u^2 = (c-a)/(b-a)) (hv : v^2 = 1-(c-a)/(b-a)) :
    (HalfX L a b c ∧ HalfX L b a c ∧ HalfX L c a b) ↔ u ∈ L ∧ v ∈ L := by
  have eu : u^2 * (b-a) = c-a := (eq_div_iff hd).mp hu
  have ev : v^2 * (b-a) = b-c := by
    rw [hv, sub_mul, div_mul_cancel₀ _ hd]
    ring
  have e1 : ((b-a)*u)^2 = (a-b)*(a-c) := by
    rw [mul_pow]
    linear_combination (b-a) * eu
  have e2 : ((b-a)*v)^2 = (b-a)*(b-c) := by
    rw [mul_pow]
    linear_combination (b-a) * ev
  have e3 : (i*(b-a)*u*v)^2 = (c-a)*(c-b) := by
    calc
      _ = -(u^2*(b-a))*(v^2*(b-a)) := by
        rw [mul_pow, mul_pow, mul_pow, hi']
        ring
      _ = _ := by rw [eu, ev]; ring
  rw [halfX_iff L ha e1, halfX_iff L hb e2, halfX_iff L hc e3]
  have hba := L.sub_mem hb ha
  constructor
  · rintro ⟨h1,h2,_⟩
    exact ⟨by simpa only [mul_div_cancel_left₀ _ hd] using L.div_mem h1 hba,
      by simpa only [mul_div_cancel_left₀ _ hd] using L.div_mem h2 hba⟩
  · rintro ⟨h1,h2⟩
    exact ⟨L.mul_mem hba h1, L.mul_mem hba h2, L.mul_mem (L.mul_mem (L.mul_mem hi hba) h1) h2⟩

/-- If one of λ, 1-λ or λ(1-λ) is a square in the ground field,
adjoining just one of the two square roots suffices. -/
theorem one_root_suffices {u v : F} (hu : u ≠ 0)
    (hs : (∃ r ∈ L, r^2 = u^2) ∨ (∃ r ∈ L, r^2 = v^2) ∨
          (∃ r ∈ L, r^2 = u^2*v^2)) :
    (∀ M : Subfield F, L ≤ M → u ∈ M → v ∈ M) ∨
    (∀ M : Subfield F, L ≤ M → v ∈ M → u ∈ M) := by
  have lift : ∀ a b : F, a ∈ L → a^2 = b^2 → b ∈ L := by
    intro a b ha hab
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab.symm with e | e
    · rw [e]
      exact ha
    · rw [e]
      exact L.neg_mem ha
  rcases hs with ⟨r,hr,e⟩ | ⟨r,hr,e⟩ | ⟨r,hr,e⟩
  · exact Or.inr (fun _ h _ => h (lift r u hr e))
  · exact Or.inl (fun _ h _ => h (lift r v hr e))
  · left
    intro M h hm
    have huv := lift r (u*v) hr (by rw [mul_pow, e])
    simpa only [mul_div_cancel_left₀ _ hu] using M.div_mem (h huv) hm

end Local
end Quartic
