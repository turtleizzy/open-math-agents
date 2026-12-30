import Dec30NXLeft
import Dec30NXRight

/-! Splitting the three divisibilities between the two determinant factors. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual

set_option maxHeartbeats 2000000

def Tests (v : Vec Eis) (p : Eis) : Prop :=
  3*kappa v ∣ leftTest v p ∧ gamma v ∣ rightTest v p

def Divides (d : ℤ) (u : Vec ℤ) : Prop := d ∣ u.r ∧ d ∣ u.s ∧ d ∣ u.t

theorem necessary {v : Vec Eis} {p : Eis} (h : zeroLine v)
    (hd : denominator v≠0) (ht : Divides (denominator v) (triples v p)) :
    Tests v p := by
  unfold denominator at hd ht
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ht
  have l := split_left h p
  have r := split_right h p
  rw [hy,hz] at l
  rw [hx,hy,hz] at r
  constructor
  · refine ⟨(pairProd v).im*z-(pairProd v).re*y,?_⟩
    apply mul_left_cancel₀ (right_ne_zero_of_mul hd)
    linear_combination l
  · refine ⟨v.s.norm*x+((pairProd v).im-(pairProd v).re)*y+(pairProd v).re*z,?_⟩
    apply mul_left_cancel₀ (left_ne_zero_of_mul hd)
    linear_combination -r

theorem test_factors {v : Vec Eis} {p : Eis} (h : zeroLine v) (t : Tests v p) :
    Divides (3*kappa v) (sc v.s.norm (triples v p)) ∧
    Divides (gamma v) (sc v.s.norm (triples v p)) := by
  simp only [Divides,sc]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [at_k_x h]
    exact dvd_add (dvd_mul_of_dvd_right t.1 _) (dvd_mul_right _ _)
  · rw [at_k_y h]
    exact dvd_add (dvd_mul_of_dvd_right t.1 _) (dvd_mul_right _ _)
  · rw [at_k_z h]
    exact dvd_add (dvd_mul_of_dvd_right t.1 _) (dvd_mul_right _ _)
  · rw [at_g_x h]
    exact dvd_add (dvd_mul_of_dvd_right t.2 _) (dvd_mul_right _ _)
  · rw [at_g_y h]
    exact dvd_sub (dvd_mul_of_dvd_right t.2 _) (dvd_mul_right _ _)
  · rw [at_g_z h]
    exact dvd_sub (dvd_mul_of_dvd_right t.2 _) (dvd_mul_right _ _)

theorem test_product {v : Vec Eis} {p : Eis} (h : zeroLine v) (t : Tests v p) :
    Divides (denominator v)
      (sc ((Int.gcd (3*kappa v) (gamma v):ℤ)*v.s.norm) (triples v p)) := by
  have combine {a b u x : ℤ} (ha : a ∣ u*x) (hb : b ∣ u*x) :
      a*b ∣ ((Int.gcd a b : ℤ)*u)*x := by
    obtain ⟨q,hq⟩ := ha
    obtain ⟨r,hr⟩ := hb
    refine ⟨Int.gcdA a b*r+Int.gcdB a b*q,?_⟩
    rw [Int.gcd_eq_gcd_ab]
    linear_combination a*Int.gcdA a b*hr+b*Int.gcdB a b*hq
  have h₀ := test_factors h t
  exact ⟨combine h₀.1.1 h₀.2.1,combine h₀.1.2.1 h₀.2.2.1,combine h₀.1.2.2 h₀.2.2.2⟩

theorem coprime_iff {v : Vec Eis} {p : Eis} (h : zeroLine v)
    (hd : denominator v≠0) (hg : IsCoprime (3*kappa v) (gamma v))
    (hu : IsCoprime (denominator v) v.s.norm) :
    Divides (denominator v) (triples v p) ↔ Tests v p := by
  refine ⟨necessary h hd,fun t => ?_⟩
  have q := test_factors h t
  exact ⟨hu.dvd_of_dvd_mul_left (hg.mul_dvd q.1.1 q.2.1),
    hu.dvd_of_dvd_mul_left (hg.mul_dvd q.1.2.1 q.2.2.1),
    hu.dvd_of_dvd_mul_left (hg.mul_dvd q.1.2.2 q.2.2.2)⟩

#print axioms necessary
#print axioms test_factors
#print axioms test_product
#print axioms coprime_iff

end ThreeCubesResearch.NX
