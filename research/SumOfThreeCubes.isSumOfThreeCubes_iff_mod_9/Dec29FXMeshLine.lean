import Dec29FXMeshProjection

/-! Congruences on a common affine line. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact Finset

def rowCubic (a b e f l : ℤ) := a*l^3 + 3*b*l^2 + 3*e*l + f
def rowDeriv (a b e l : ℤ) := a*l^2 + 2*b*l + e

def LineHit (T : ℕ → Vec) (t p : ℕ) (X V : Vec) (a b e f : ℤ) : Prop :=
  ∃ q k : ℕ, ∃ l : ℤ, 0 < q ∧ t^51 ≤ p^k ∧ p^k ∣ q ∧ T q = X + l • V ∧
    (p:ℤ)^k ∣ rowCubic a b e f l ∧ (p:ℤ)^k ∣ rowDeriv a b e l

def lined (X V : Vec) (D E : ℤ) := D • X + E • V

variable {T : ℕ → Vec} {n a b e f l D E : ℤ} {L : Equations}
  {S G : Finset ℕ} {V U v w X : Vec} {p t : ℕ}

theorem row_value (X V : Vec) (n l : ℤ) :
    cube (X + l • V) - n =
      rowCubic (cube V) (polar X V) (polar V X) (cube X-n) l := by
  simp only [cube,polar,rowCubic,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem row_tangent (X V : Vec) (h l : ℤ) :
    polar (h • V) (X+l • V) = h*rowDeriv (cube V) (polar X V) (polar V X) l := by
  simp only [cube,polar,rowDeriv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem prime_rows (r : Model L) (u : Slice T n t S L)
    (par : ∀ w ∈ r.rows, cross V w = 0) (ord : dot U V = 1)
    (notAll : ¬ allNormals L) (tp : 2 ≤ t) (len : S.card ≤ 3) :
    ∃ p ∈ S, LineHit T t p r.base V (cube V) (polar r.base V)
      (polar V r.base) (cube r.base - n) := by
  obtain ⟨v,hv,nv⟩ := u.toModel.varies notAll
  have d := r.transfer par (r.between u.toModel (Set.Subset.refl _))
  have h := r.transfer par (u.toModel.dir hv)
  let l := dot U (u.base - r.base)
  let b := dot U v
  have eqX : u.base = r.base + l • V :=
    sub_eq_iff_eq_add'.mp (primitive_multiple ord (flip_cross d))
  have eqV : v = b • V := primitive_multiple ord (flip_cross h)
  have bn : b ≠ 0 := fun eb => nv (by rw [eqV,eb,zero_smul])
  obtain ⟨j,nj⟩ := exists_coord (dot_ne ord)
  have sb : |b| ≤ (t:ℤ)^78 := by
    apply (scale_le nj b).trans
    rw [mul_comm]
    exact (show b*V j = v j from (congrFun eqV j).symm) ▸ u.width v hv j
  obtain ⟨p,hp,⟨c⟩⟩ := u.piece tp len bn sb (by decide : 3*51+78 < 233)
  have div : (p:ℤ)^c.k ∣ u.m := by
    rw [←Nat.cast_pow]
    exact Int.ofNat_dvd.mpr c.power
  refine ⟨p,hp,u.q,c.k,l,u.qp,c.large,c.power.trans u.div,
    u.point.symm.trans eqX,?_,?_⟩
  · rw [←row_value,←eqX]
    exact div.trans u.level
  · apply c.cancel
    rw [←row_tangent,←eqV,←eqX]
    exact u.tan v hv

theorem Common.line_sites (c : Common T n t S L) (tp : 2 ≤ t)
    (r : Slice T n t G L) (v0 : v ∈ r.rows) (nv : v ≠ 0)
    (par : ∀ w ∈ r.rows, cross v w = 0) :
    ∃ (V : Vec) (Z : Finset ℕ), (∀ i, |V i| ≤ (t:ℤ)^78) ∧
      Z ⊆ S ∧ Z.card = c.sets.card ∧
      ∀ p ∈ Z, LineHit T t p r.base V (cube V) (polar r.base V)
        (polar V r.base) (cube r.base-n) := by
  obtain ⟨d,V,U,dp,eq,un⟩ := primitive nv
  have short (i) : |V i| ≤ (t:ℤ)^78 := by
    apply (scale_le dp.ne' _).trans
    change |(d • V) i| ≤ _
    rw [←eq]
    exact r.width v v0 i
  have tangent (w) (hw : w ∈ r.rows) : cross V w = 0 := by
    have h := par w hw
    rw [eq,cross_smul] at h
    exact (smul_eq_zero.mp h).resolve_left dp.ne'
  have no : ¬allNormals L := fun h => nv ((r.toModel.dir v0).null h)
  obtain ⟨Z,sub,len,ok⟩ := c.choose_sites _ (fun F hf u =>
    prime_rows r.toModel u tangent un no tp (c.tiny F hf))
  exact ⟨V,Z,short,sub,len,ok⟩

theorem lined_congr {m : ℤ} (z : m ∣ E - D*l) (i : Fin 3) :
    m ∣ lined X V D E i - D*(X + l • V) i := by
  simp only [lined,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert dvd_mul_of_dvd_right z (V i) using 1 <;> try rfl
  ring

theorem LineHit.direct (h : LineHit T t p X V a b e f) :
    Accurate T p t 51 (lined X V (2*(b^2-a*e)) (a*f-b*e)) (2*(b^2-a*e)) := by
  obtain ⟨q,k,l,qp,big,pq,eq,u,w⟩ := h
  have z : (p:ℤ)^k ∣ a*f-b*e-2*(b^2-a*e)*l := by
    convert dvd_sub (dvd_mul_of_dvd_right u a) (dvd_mul_of_dvd_right w (a*l+b))
      using 1 <;> try rfl
    unfold rowCubic rowDeriv
    ring
  refine ⟨q,qp,k,big,pq,?_⟩
  rw [eq]
  exact lined_congr z

theorem LineHit.triple (h : LineHit T t p X V a b e f) (tp : 2 ≤ t) (hp : p.Prime)
    (z : 2*(b^2-a*e) = 0) :
    Accurate T p t 25 (lined X V a (-b)) a := by
  obtain ⟨q,k,l,qp,big,pq,eq,_,w⟩ := h
  have z0 : b^2-a*e=0 := (mul_eq_zero.mp z).resolve_left (by decide)
  have sq : (p:ℤ)^k ∣ (-b-a*l)^2 := by
    have hm : (-b-a*l)^2 = a*rowDeriv a b e l := by
      unfold rowDeriv
      linear_combination z0
    rw [hm]
    exact dvd_mul_of_dvd_right w _
  let j := (k+1)/2
  have small : t^25 ≤ p^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [←pow_mul,←pow_mul]
    have pp := hp.pos
    exact ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 25*2 ≤ 51)).trans big).trans
      (Nat.pow_le_pow_right pp (by unfold j; omega))
  have div : p^j ∣ q := (pow_dvd_pow p (by unfold j; omega : j ≤ k)).trans pq
  have lin : (p:ℤ)^j ∣ -b-a*l := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases e0 : -b-a*l=0
    · rw [e0]; exact dvd_zero _
    rw [_root_.sq, padicValInt_dvd_iff, padicValInt.mul e0 e0] at sq
    rw [padicValInt_dvd_iff]
    have := mul_ne_zero e0 e0
    unfold j
    omega
  refine ⟨q,qp,j,small,div,?_⟩
  rw [eq]
  exact lined_congr lin

#print axioms Common.line_sites
#print axioms LineHit.direct
#print axioms LineHit.triple

end ThreeCubesResearch.MeshSharp
