import Dec26GridCubic
import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact division in the pure cubic algebra by factors of d θ - z.
All statements hold over commutative rings, including at repeated roots. -/

namespace ThreeCubesResearch.NormGrid
namespace Factors
variable {R : Type*} [CommRing R]

def lin (d z : R) : Vec R := ⟨-z,d,0⟩
def value (d z : R) (B : Vec R) : R := d^2*B.r+d*z*B.s+z^2*B.t

theorem adj_mul (n : R) (A B : Vec R) :
    adj n (mul n A B) = mul n (adj n A) (adj n B) := by
  apply Vec.ext <;> simp only [adj,mul] <;> ring

theorem assoc (n : R) (A B C : Vec R) :
    mul n (mul n A B) C = mul n A (mul n B C) := by
  apply Vec.ext <;> simp only [mul] <;> ring

theorem mult_adjoint (n : R) (A B : Vec R) :
    mul n (mul n A B) (adj n B) = sc (N n B) A := by
  rw [assoc,mul_comm n B,←assoc,adj_cancel]

variable {n d z : R} {A B : Vec R}

theorem product (h : mul n A B = lin d z) :
    N n A*N n B=n*d^3-z^3 := by
  rw [← norm_mul,h]
  simp only [N,lin]
  ring

theorem evaluate (h : mul n A B = lin d z) :
    value d z B = N n B*(adj n A).t := by
  have e : mul n (adj n (lin d z)) B = sc (N n B) (adj n A) := by
    rw [←h,adj_mul,adj_cancel]
  have t := congrArg Vec.t e
  simp only [mul,sc,adj,lin] at t
  simp only [value,adj]
  linear_combination t

theorem bezout (h : mul n A B = lin d z) :
    value d z (adj n A)*(adj n B).t+
      (d*(adj n A).s*A.t+(adj n A).t*(d*A.s+z*A.t))*N n B=d^4 := by
  have et := congrArg Vec.t (adj_mul n A B)
  rw [h] at et
  have e := mult_adjoint n A B
  rw [h] at e
  have es := congrArg Vec.s e
  have eu := congrArg Vec.t e
  simp only [mul,lin,sc] at es eu
  have e' : d^2=(adj n A).r*(adj n B).t+(adj n A).s*(adj n B).s+
      (adj n A).t*(adj n B).r := by
    rw [←show (adj n (lin d z)).t=d^2 by simp [adj,lin]]
    exact et
  unfold value
  linear_combination -d^2*e' - (d*(adj n A).s+z*(adj n A).t)*eu-d*(adj n A).t*es

theorem cp_norm (h : mul n A B = lin d z) (hd : IsCoprime d z) :
    IsCoprime d (N n B) := by
  have cp : IsCoprime d (n*d^3-z^3) := by
    rw [show n*d^3-z^3= -(z^3)+(n*d^2)*d by ring]
    exact (hd.pow_right.neg_right).add_mul_right_right _
  rw [←product h] at cp
  exact cp.of_isCoprime_of_dvd_right (dvd_mul_left _ _)

theorem cp_adj (h : mul n A B = lin d z) (hd : IsCoprime d z) :
    IsCoprime (adj n B).t (N n B) := by
  obtain ⟨v,w,he⟩ := (cp_norm h hd).pow_left (m:=4)
  refine ⟨v*value d z (adj n A),
    w+v*(d*(adj n A).s*A.t+(adj n A).t*(d*A.s+z*A.t)),?_⟩
  linear_combination v*bezout h + he

theorem common {m : R} (h : mul n A B = lin d z) (hd : IsCoprime d z) :
    m ∣ value d z B ∧ m ∣ n*d^3-z^3 ↔ m ∣ N n B := by
  rw [evaluate h,←product h]
  constructor
  · rintro ⟨hm,hn⟩
    obtain ⟨x,y,e⟩ := cp_adj ((mul_comm n B A).trans h) hd
    rw [show N n B=x*(N n B*(adj n A).t)+y*(N n A*N n B) by
      linear_combination -(N n B)*e]
    exact dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hn _)
  · exact fun e => ⟨dvd_mul_of_dvd_left e _,dvd_mul_of_dvd_right e _⟩

#print axioms bezout
#print axioms common
end Factors
end ThreeCubesResearch.NormGrid
