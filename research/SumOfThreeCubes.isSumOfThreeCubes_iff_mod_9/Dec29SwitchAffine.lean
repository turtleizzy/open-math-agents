import Dec29SwitchBundle

/-! An affine law from a three by three determinant after removing the common factor in the two horizontal columns. -/
namespace ThreeCubesResearch.Switch

namespace Bundle

variable {B S T J V W R U : ℤ} (b : Bundle B S T J V W R U)

def x := b.j 1*b.g 1*b.z 0-b.j 0*b.g 0*b.z 1
def y := b.g 0*b.z 1-b.g 1*b.z 0
def den := (b.j 1-b.j 0)*b.g 0*b.g 1*b.d
def error (i : ℕ) := (b.j 1-b.j 0)*b.g 0*b.g 1*b.z i-b.g i*(b.x+b.j i*b.y)

theorem pos : 0< b.den := by
  have p := sub_pos.mpr (b.inc 0 1 (by decide) (by decide))
  exact mul_pos (mul_pos (mul_pos p (b.two _ (by decide)).1) (b.two _ (by decide)).1) b.dp

theorem residue : B∣b.x-b.den*S ∧ B∣b.y-b.den*T := by
  obtain ⟨u,a⟩ := b.hit 0 (by decide)
  obtain ⟨v,c⟩ := b.hit 1 (by decide)
  unfold x y den
  constructor
  · refine ⟨b.j 1*b.g 1*u-b.j 0*b.g 0*v,?_⟩
    linear_combination b.j 1*b.g 1*a-b.j 0*b.g 0*c
  · refine ⟨b.g 0*v-b.g 1*u,?_⟩
    linear_combination b.g 0*c-b.g 1*a

theorem modulus {i : ℕ} (hi : i≤10) : B∣b.error i := by
  obtain ⟨⟨m,u⟩,⟨n,v⟩⟩ := b.residue
  obtain ⟨l,w⟩ := b.hit i hi
  refine ⟨(b.j 1-b.j 0)*b.g 0*b.g 1*l-b.g i*(m+b.j i*n),?_⟩
  unfold error
  unfold den at u v
  linear_combination (b.j 1-b.j 0)*b.g 0*b.g 1*w-b.g i*u-b.g i*b.j i*v

theorem affine (bd : 6*J*V^2*W< B) {i : ℕ} (hi : i≤10) :
    b.den*b.z i=b.d*b.g i*(b.x+b.j i*b.y) := by
  have j (a : ℕ) (l : a≤10) : |b.j a|≤ J := by rw [abs_of_nonneg (b.jp _ l)];exact b.one _ l
  have g (a : ℕ) (l : a≤10) : |b.g a|≤ V := by
    rw [abs_of_pos (b.two _ l).1];exact (b.two _ l).2
  have r (a h m l : ℕ) (pa : a≤10) (ph : h≤10) (pm : m≤10) (pl : l≤10) :
      |b.j a*b.g h*b.g m*b.z l|≤ J*V^2*W := by
    have j0 := (b.jp 0 (by decide)).trans (b.one _ (by decide))
    have v0 := (b.two 0 (by decide)).1.trans_le (b.two _ (by decide)).2
    rw [abs_mul,abs_mul,abs_mul,sq,←mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul (j _ pa) (g _ ph) (abs_nonneg _) j0)
      (g _ pm) (abs_nonneg _) (by positivity)) (b.three _ pl) (abs_nonneg _) (by positivity)
  have e : b.error i=0 := by
    by_contra ne
    have l := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr (b.modulus hi))
    apply bd.not_ge
    apply l.trans
    unfold error x y
    apply abs_le.mpr
    have a : 0≤(10:ℕ) := by decide
    have c : 1≤(10:ℕ) := by decide
    have r₁ := abs_le.mp (r 1 0 1 i c a c hi)
    have r₂ := abs_le.mp (r 0 0 1 i a a c hi)
    have r₃ := abs_le.mp (r 1 i 1 0 c hi c a)
    have r₄ := abs_le.mp (r 0 i 0 1 a hi a c)
    have r₅ := abs_le.mp (r i i 0 1 hi hi a c)
    have r₆ := abs_le.mp (r i i 1 0 hi hi c a)
    constructor <;> linarith
  unfold den
  unfold error at e
  linear_combination b.d*e

#print axioms affine

end Bundle

end ThreeCubesResearch.Switch
