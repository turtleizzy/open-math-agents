import Dec30QCOrbitExtract

/-! One quadratic, one cubic and one divisibility condition, with exact recovery of the three integers. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix EisensteinResidual QuadraticAlgebra

def F (b : Eis) := b.re + b.im

structure Test (n : ℤ) (q : Eis) (u : Vec Eis) : Prop where
  nonzero : d n u ≠ 0
  iso : h n u = 0
  link : q.norm * F (out n q u) = (d n u)^3
  divides : (d n u:Eis)^2 ∣ out n q u

variable {n : ℤ} {u : Vec Eis} {q b : Eis}

theorem norm_identity (hu : h n u = 0) :
    (out n q u).norm = q.norm * ((f n u)^3+n*(d n u)^3) := by
  rw [out,map_mul,norm_star,←norm_R]
  unfold h at hu
  simp [f,d,N,hu]

theorem mark_of_column (hd : d n u ≠ 0)
    (he : out n q u = (d n u:Eis)^2 * b) :
    q.norm * F (out n q u) = (d n u)^3 ↔ d n u = q.norm * F b := by
  rw [he,←Int.cast_pow]
  have hf : F (((d n u ^ 2 : ℤ):Eis)*b) = d n u ^2 * F b := by
    unfold F
    simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
    ring
  rw [hf]
  constructor
  · intro e
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -e
  · intro e
    linear_combination -(d n u)^2 * e

theorem recover_column (t : Test n q u)
    (he : out n q u = (d n u:Eis)^2 * b) :
    ∃ x : ℤ, f n u = -d n u*x ∧ x^3+b.re^3+b.im^3=n := by
  have hm := (mark_of_column t.nonzero he).mp t.link
  have hq : q.norm ≠ 0 := by
    intro hq
    exact t.nonzero (by rw [hm,hq,zero_mul])
  have e := norm_identity (q:=q) t.iso
  rw [he,map_mul,map_pow,norm_intCast,Int.cast_id] at e
  have eq : (f n u)^3=(d n u)^3*(b.re^3+b.im^3-n) := by
    rw [pair_cube]
    change (f n u)^3=(d n u)^3*(F b*b.norm-n)
    apply mul_left_cancel₀ hq
    linear_combination -e + (d n u)^3*b.norm * hm
  obtain ⟨a,ha⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp ⟨_,eq⟩
  refine ⟨-a,by rw [ha]; ring,?_⟩
  rw [ha] at eq
  apply mul_left_cancel₀ (pow_ne_zero 3 t.nonzero)
  linear_combination -eq

#print axioms norm_identity
#print axioms mark_of_column
#print axioms recover_column

end Sim

end ThreeCubesResearch.QC
