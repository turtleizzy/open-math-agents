import Dec30LadderTag

/-! The primitive directions supplied by any short frame at a prime power. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Switch

/-- A pair in the congruence lattice with determinant equal to the prime power. -/
structure Frame (A W : Vec) (p B : ℕ) (R : ℤ) where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  first : Lattice A W B x y
  next : Lattice A W B u v
  det : x*v-y*u=B
  unit : ¬(p:ℤ)∣x
  bounds : |x|≤ R ∧ |y|≤ R ∧ |u|≤ R ∧ |v|≤ R

variable {A W : Vec} {p B t h : ℕ} {R : ℤ} (F : Frame A W p B R)

def Frame.X (i : ℕ) := F.x+(p:ℤ)*i*F.u
def Frame.Y (i : ℕ) := F.y+(p:ℤ)*i*F.v
def width (t p : ℕ) := 1+(p:ℤ)*(2*t)

theorem Frame.primitive (i : ℕ) : ¬(p:ℤ)∣F.X i := by
  intro v
  have l := dvd_sub v (dvd_mul_of_dvd_left (dvd_mul_right (p:ℤ) (i:ℤ)) F.u)
  rw [Frame.X,add_sub_cancel_right] at l
  exact F.unit l

theorem Frame.notzero (i : ℕ) : F.X i≠0 := fun h =>
  F.primitive i (h.symm ▸ dvd_zero _)

theorem Frame.localUnit (hp : p.Prime) (e : B=p^h) (i : ℕ) :
    IsCoprime (B:ℤ) (F.X i) := by
  have k : IsCoprime (p:ℤ) (F.X i) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact fun d => F.primitive i (Int.natCast_dvd.mpr d)
  rw [show (B:ℤ)=(p:ℤ)^h by exact_mod_cast e]
  exact k.pow_left

theorem Frame.area (i : ℕ) : F.X i*F.v-F.Y i*F.u=B := by
  unfold X Y
  linear_combination F.det

theorem Frame.coprime (hp : p.Prime) (e : B=p^h) (i : ℕ) :
    IsCoprime (F.X i) (F.Y i) := by
  obtain ⟨a,b,l⟩ := F.localUnit hp e i
  refine ⟨a*F.v+b,-a*F.u,?_⟩
  linear_combination a*F.area i+l

theorem Frame.lattice (i : ℕ) : Lattice A W B (F.X i) (F.Y i) := by
  obtain ⟨a,b⟩ := F.first
  obtain ⟨c,d⟩ := F.next
  refine ⟨a+p*i*c,?_⟩
  unfold X Y
  linear_combination b+(p:ℤ)*i*d

theorem Frame.separate (hp : 0< p) (bp : 0< B) {i j : ℕ}
    (h : F.X i*F.Y j=F.X j*F.Y i) : i=j := by
  have k : ((p:ℤ)*B)*((j:ℤ)-i)=0 := by
    unfold X Y at h
    linear_combination h - (p:ℤ)*(j-i:ℤ)*F.det
  have z := (mul_eq_zero.mp k).resolve_left (by positivity)
  omega

#print axioms Frame.coprime
#print axioms Frame.separate

end ThreeCubesResearch.Ladder
