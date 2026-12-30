import Dec30QCSolidPerturb
import Dec30QCSolidForm

/-! A line of controlled lattice vectors and the polynomial governing its twist norms. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

def family (n m : ℤ) (B P V : Vec Eis) (t : ℤ) : Vec Eis :=
  shift B m (mul (n:Eis) (translate V t) P)

theorem line (n m : ℤ) (B P V : Vec Eis) (t i : ℤ) :
    shift (family n m B P V t) i (sc (m:Eis) P) = family n m B P V (t+i) := by
  apply Vec.ext <;> simp only [family,shift,mul,translate,sc,Int.cast_add] <;> ring

variable {n m d : ℤ} {B P U : Vec Eis}

theorem join (V : Vec Eis) (m t : ℤ) (e : mul (n:Eis) U P=sc (d:Eis) B) :
    sc (d:Eis) (family n m B P V t) =
      mul (n:Eis) (translate (shift U (d*m) V) (d*m*t)) P := by
  have r := congrArg Vec.r e
  have s := congrArg Vec.s e
  have h := congrArg Vec.t e
  apply Vec.ext <;> simp only [family,shift,mul,translate,sc,Int.cast_mul] at r s h ⊢
  · linear_combination -r
  · linear_combination -s
  · linear_combination -h

theorem exact_line {β q₀ q : Eis} {V : Vec Eis} {t : ℤ}
    (hb : β ≠ 0)
    (hp : N (n:Eis) P=q₀*β)
    (e : mul (n:Eis) U P=sc (d:Eis) B)
    (he : N (n:Eis) (family n m B P V t)=q*β) :
    (d:Eis)^3*q=(form n (shift U (d*m) V)).val (d*m*t)*q₀ := by
  have h := congrArg (N (n:Eis)) (join V m t e)
  rw [norm_sc,NormGrid.norm_mul,hp,he,←Form.norm_value] at h
  apply mul_right_cancel₀ hb
  linear_combination h

theorem norm_line {β q₀ q : Eis} {V : Vec Eis} {t : ℤ}
    (hb : β ≠ 0) (hd : 0 < d) (hn : q₀.norm=d)
    (hp : N (n:Eis) P=q₀*β)
    (e : mul (n:Eis) U P=sc (d:Eis) B)
    (he : N (n:Eis) (family n m B P V t)=q*β) :
    d^5*q.norm=((form n (shift U (d*m) V)).val (d*m*t)).norm := by
  have r := exact_line hb hp e he
  have v := congrArg (fun a : Eis => a.norm) r
  rw [map_mul,map_pow,norm_intCast,Int.cast_id,map_mul,hn] at v
  apply mul_left_cancel₀ hd.ne'
  linear_combination v

theorem family_data {x β q : Eis} {k : ℤ} (V : Vec Eis) (t : ℤ)
    (hz : β ∣ (n:Eis)-x^3) (hp : β ∣ ev x P)
    (hB : β ∣ ev x B) (he : N (n:Eis) B=q*β)
    (hs : Shape B k) (hm : 3 ∣ m) (ha : Avoid m q.norm) :
    ∃ u : Eis, Shape (family n m B P V t) k ∧ β ∣ ev x (family n m B P V t) ∧
      N (n:Eis) (family n m B P V t)=u*β ∧ Avoid m u.norm := by
  have hc : β ∣ ev x (mul (n:Eis) (translate V t) P) := by
    rw [eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left hz _)
  obtain ⟨u,hu⟩ := perturb m hz hB hc he
  exact ⟨_,retain_shape hs hm _,move_eval m hB hc,hu,retain ha u⟩

#print axioms line
#print axioms exact_line
#print axioms norm_line
#print axioms family_data

end Flag.Solid

end ThreeCubesResearch.QC
