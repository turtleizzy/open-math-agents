import Dec27MarkedSeed
import Dec27IDRows

/-! A family of genuine rows whose signed displacement carries the prescribed divisor. -/
namespace ThreeCubesResearch.MarkedShift
open Dec27GE

variable {n m M g b d l u t a c j : ℤ}

def P (g b d : ℤ) := b^2+3*g*d
def T (g b u : ℤ) := b-3*g*u
def D (g b d u : ℤ) := d+u*(T g b u+b)
def C (g b l u : ℤ) := l+3*u*((T g b u)^2+T g b u*b+b^2)
def R (g b l d u : ℤ) := l-3*b*d+3*u*P g b d
def W (g b l d u : ℤ) := 6*(D g b d u)^3*C g b l u-3*D g b d u*T g b u
def X (g b l d u : ℤ) := T g b u-3*(D g b d u)^2*C g b l u
def J12 (g b l d u : ℤ) := R g b l d u*(2*C g b l u-R g b l d u)-4*g

theorem invariant (g b l d u : ℤ) :
    (T g b u)^3+g*C g b l u=b^3+g*l ∧
    (T g b u)^2+3*g*D g b d u=P g b d ∧
    C g b l u-3*D g b d u*T g b u=R g b l d u := by
  unfold C D R P T
  constructor
  · ring
  constructor <;> ring

theorem displ (g b l d u : ℤ) :
    J12 g b l d u = (C g b l u)^2-9*(D g b d u)^2*(T g b u)^2-4*g := by
  unfold J12
  rw [← (invariant g b l d u).2.2]
  ring

theorem mark (h : Seed n m g b l d) (hu : m∣u) : m∣J12 g b l d u := by
  have ht : T g b u ≡ b [ZMOD m] := by
    rw [Int.modEq_iff_dvd, T,sub_sub_cancel]
    exact dvd_mul_of_dvd_right hu _
  have ha : D g b d u ≡ d [ZMOD m] := by
    rw [Int.modEq_iff_dvd, D, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hu _)
  have hc : C g b l u ≡ l [ZMOD m] := by
    rw [Int.modEq_iff_dvd, C, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _)
  have he := ((hc.pow 2).trans h.2).trans
    ((((ha.pow 2).mul_left 9).mul (ht.pow 2)).add_left (4*g)).symm
  rw [displ, show ∀ x y z : ℤ, x-y-z=x-(z+y) by intros;ring]
  exact he.symm.dvd

private theorem parity (h : 12*j=c^2-9*a^2*t^2-4*g) :
    6*a^3*c-3*a*t ≡ c [ZMOD 2] := by
  have he : c^2 ≡ (6*a^3*c-3*a*t)^2 [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨18*a^6*c^2-18*a^4*c*t-6*j-2*g,by linear_combination h⟩
  have f (z : ℤ) : z^2 ≡ z [ZMOD 2] := by
    change z^2 ≡ z [ZMOD ((2:ℕ):ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow]
    exact (by decide +kernel : ∀ w : ZMod 2, w^2=w) _
  exact ((f _).symm.trans (he.trans (f _))).symm

def HitRow (n M x c A J : ℤ) : Prop :=
  ∃ j : ℤ, M∣j ∧ 12*j=J ∧ Row n x c (A^2-4*j) ∧
    ∃ y z : ℤ, y+z=c ∧ y-z=A ∧ x^3+y^3+z^3=n+3*c*j

theorem family_of_dvd (h : n = b^3+g*l) (hu : 12*M∣J12 g b l d u) :
    HitRow n M (X g b l d u) (C g b l u) (W g b l d u) (J12 g b l d u) := by
  obtain ⟨k,hk⟩ := hu
  have hj : 12*(M*k) = J12 g b l d u := by rw [hk,mul_assoc]
  have e := hj.trans (displ g b l d u)
  have hn := h.trans (invariant g b l d u).1.symm
  refine ⟨M*k,dvd_mul_right _ _,hj,ID.shifted_row ?_ rfl rfl (parity e)⟩
  linear_combination 4*hn+C g b l u*e

theorem family (h : Seed n (12*M) g b l d) (hu : 12*M∣u) :
    HitRow n M (X g b l d u) (C g b l u) (W g b l d u) (J12 g b l d u) :=
  family_of_dvd h.1 (mark h hu)

theorem exact_of_short {x A J : ℤ} (h : HitRow n M x c A J) (hs : |J| < 12*M) :
    ∃ y z : ℤ, y+z=c ∧ x^3+y^3+z^3=n := by
  obtain ⟨j,hd,hj,hr,_⟩ := h
  have hz : J=0 := by
    have hv : 12*M∣J := hj ▸ mul_dvd_mul_left _ hd
    by_contra hx
    have ha : 12*M∣|J| := by
      rcases le_total 0 J with h₁|h₂
      · rwa [abs_of_nonneg h₁]
      · rwa [abs_of_nonpos h₂,dvd_neg]
    have := Int.le_of_dvd (abs_pos.mpr hx) ha
    omega
  have hj0 : j=0 := by omega
  exact row_square hr (u:=A) (by simp [hj0])

#print axioms family
#print axioms exact_of_short
end ThreeCubesResearch.MarkedShift
