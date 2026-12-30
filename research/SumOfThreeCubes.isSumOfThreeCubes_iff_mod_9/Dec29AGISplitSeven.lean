import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-! Two sections integral at three on levels 3 mod 9.
The first denominator is supported on split primes away from the level. -/
namespace ThreeCubesResearch.AGI.SplitSeven

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

def k (w : ℤ) := 1+3*w
def C (w : ℤ) := 3*w^2+3*w+1
def E (w : ℤ) := 9*w^4-9*w^3-3*w^2+3*w+1
def L (w : ℤ) := 6*w^3-3*w-1
def A (w : ℤ) := 9*w^3-6*w-2
def B (w : ℤ) := -9*w^3+3*w+1
def J (w : ℤ) := 36*w^4+45*w^3+42*w^2+21*w+4

def d (w : ℤ) := C w ^ 2 * E w
def x (w : ℤ) := -81*w^9+243*w^7+81*w^6-162*w^5-108*w^4+9*w^3+27*w^2+9*w+1
def y (w : ℤ) := 81*w^9-81*w^5-54*w^4+18*w^3+27*w^2+9*w+1
def z (w : ℤ) := k w ^ 2 * C w * E w

def t (w : ℤ) := k w ^ 5 * C w
def X (w : ℤ) := B w * k w ^ 5 - 3* L w ^ 3
def Y (w : ℤ) := A w * k w ^ 5 + 3* L w ^ 3
def Z (w : ℤ) := k w ^ 2 * C w * J w

theorem split (w : ℤ) :
    A w + B w = -k w ∧ A w-B w = 3*L w ∧
    A w^2 + A w * B w + B w^2 = 3*C w*E w ∧
    A w*B w*(A w+B w) + (k w^2)^3 = 3*k w*C w^3 ∧
    k w^5 + 3*L w^2 = C w*J w := by
  unfold A B L k C E J
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem level (w : ℤ) :
    x w^3+y w^3+z w^3 = 3*k w*d w^3 := by
  unfold x y z d k C E
  ring

theorem levelSeven (w : ℤ) :
    X w^3+Y w^3+Z w^3 = 3*k w*t w^3 := by
  unfold X Y Z t k C J L A B
  ring

theorem sum (w : ℤ) :
    x w+y w = -k w*(k w^2 + C w*E w*(-3)) ∧
    X w+Y w = -k w^6 := by
  unfold X Y x y C E k A B
  constructor <;> ring

theorem positive (w : ℤ) : 0 < C w ∧ 0 < E w ∧ k w ≠ 0 := by
  have hk : k w ≠ 0 := by unfold k; omega
  have hc : 0 < C w := by
    have h : 12*C w = (2*k w+1)^2+3 := by unfold C k; ring
    nlinarith [sq_nonneg (2*k w+1)]
  have he : 4*C w*E w=k w^2+3*L w^2 := by unfold k L C E; ring
  refine ⟨hc,?_,hk⟩
  by_contra! h
  have hle : 4*C w*E w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  nlinarith [sq_pos_of_ne_zero hk,sq_nonneg (L w)]

theorem coprimeCE (w : ℤ) : IsCoprime (C w) (E w) := by
  refine ⟨1-w*(3*w^2-6*w+4),w,?_⟩
  unfold C E
  ring

theorem coprimeK (w : ℤ) : IsCoprime (k w) (C w*E w) := by
  apply IsCoprime.mul_right
  · refine ⟨-k w-1,3,?_⟩
    unfold k C
    ring
  · refine ⟨-(k w^3-7*k w^2+12*k w+2),9,?_⟩
    unfold k E
    ring

theorem coprimeThree (w : ℤ) : IsCoprime (3 : ℤ) (C w*E w) := by
  apply IsCoprime.mul_right
  · refine ⟨-w^2-w,1,?_⟩
    unfold C
    ring
  · refine ⟨-3*w^4+3*w^3+w^2-w,1,?_⟩
    unfold E
    ring

theorem exactPair (w : ℤ) : IsCoprime (x w+y w) (d w) := by
  rw [(sum w).1]
  unfold d
  have hk := coprimeK w
  have hh : IsCoprime (k w^2+C w*E w*(-3)) (C w*E w) :=
    hk.pow_left.add_mul_left_left (-3)
  have h := hk.neg_left.mul_left hh
  exact h.of_mul_right_left.pow_right.mul_right h.of_mul_right_right

theorem exactDenominator (w b : ℤ)
    (hx : d w ∣ b*x w) (hy : d w ∣ b*y w) : d w ∣ b := by
  apply (exactPair w).symm.dvd_of_dvd_mul_right
  rw [mul_add]
  exact dvd_add hx hy

theorem coprimeLevel (w : ℤ) : IsCoprime (3*k w) (d w) := by
  have h := (coprimeThree w).mul_left (coprimeK w)
  exact h.of_mul_right_left.pow_right.mul_right h.of_mul_right_right

theorem commonPart (w : ℤ) : IsCoprime (C w*E w) (k w^5) :=
  (coprimeK w).symm.pow_right

theorem split_aux {p : ℕ} [hp : Fact p.Prime] {a b : ZMod p}
    (ha : a+b ≠ 0) (hb : a^2+a*b+b^2=0) (ht : (3 : ZMod p) ≠ 0) :
    3 ∣ p - 1 := by
  have h : b ≠ 0 := by
    intro h0
    simp [h0] at hb ha
    exact ha hb
  have hs : (a/b)^2+a/b+1=0 := by
    field_simp
    linear_combination hb
  have hc : (a/b)^3=1 := by
    linear_combination (a/b-1)*hs
  have h0 : a/b ≠ 0 := by intro he; simp [he] at hc
  have ho : orderOf (a/b) = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one hc) with h1|h3
    · rw [orderOf_eq_one_iff.mp h1] at hs
      exfalso
      apply ht
      linear_combination hs
    · exact h3
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)

theorem allSplit (w : ℤ) (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ d w) :
    3 ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hv : ((C w*E w : ℤ) : ZMod p) = 0 := by
    unfold d at hd
    simp only [Int.cast_mul,Int.cast_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hd ⊢
    exact hd
  have hk := ((coprimeK w).map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero
    |>.resolve_right (not_not.mpr hv)
  have ht := ((coprimeThree w).map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero
    |>.resolve_right (not_not.mpr hv)
  apply split_aux (a:=A w) (b:=B w)
  · rw [← Int.cast_add,(split w).1,Int.cast_neg]
    exact neg_ne_zero.mpr hk
  · have he := congrArg (fun t : ℤ => (t : ZMod p)) (split w).2.2.1
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_add] at he
    rw [he,mul_assoc,← Int.cast_mul,hv,mul_zero]
  · simpa using ht

#print axioms split
#print axioms level
#print axioms levelSeven
#print axioms sum
#print axioms positive
#print axioms coprimeCE
#print axioms exactPair
#print axioms exactDenominator
#print axioms coprimeLevel
#print axioms commonPart
#print axioms allSplit

end ThreeCubesResearch.AGI.SplitSeven
