import HBMTranslatedTraceGradient
import HBMTranslatedPrimitiveTriples

/-! Lattice boxes meeting the trace faces in the HBM Type II reduction.
Once the coefficient of one axis has the required size, opposite faces of
strips have uniformly bounded separation along that integral axis. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLinearFace
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedTraceGradient
open scoped Classical Matrix

def eval (a : V3 ℂ) (x : Vec) := ∑ i,a i*(x i:ℂ)

theorem difference {a : V3 ℂ} {x y : Vec} {j : Fin 3} (eq : ∀ i,i≠j→x i=y i) :
    eval a x-eval a y=a j*((x j:ℂ)-(y j:ℂ)) := by
  dsimp only [eval]
  rw [←sum_sub_distrib,←sum_erase_add _ _ (mem_univ j)]
  have z : ∑ i ∈ univ.erase j,(a i*(x i:ℂ)-a i*(y i:ℂ))=0 := by
    apply sum_eq_zero
    intro i hi
    rw [eq i (mem_erase.1 hi).1,sub_self]
  rw [z,zero_add];ring

/-- A single signed lattice cube intersected with a complex-affine strip.
Only the absolute value of one axis coefficient needs to be large. -/
theorem strip (U : Finset Vec) (T R : ℕ) (a : V3 ℂ) (j : Fin 3) {c H : ℝ} (cp : 0<c)
    (slope : c≤‖a j‖) (wid : 2*H≤c*R) (v : ℂ)
    (height : ∀ x∈U,∀ i,(x i).natAbs≤T) (thin : ∀ x∈U,‖eval a x-v‖≤H) :
    U.card≤(2*T+1)^2*(R+1) := by
  classical
  let Side := {i : Fin 3 // i≠j}
  let ix (x : U) (i : Side) : Fin (2*T+1) := ⟨(x.val i+T).toNat,by
    have b := height x.val x.property i
    have g : |x.val i|≤(T:ℤ) := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.2 b
    obtain ⟨hl,hr⟩ := abs_le.1 g
    omega⟩
  let f (x : U) := (ix x,(x.val j:ZMod (R+1)))
  have inj : Function.Injective f := by
    intro x y e
    have other (i) (h : i≠j) : x.val i=y.val i := by
      let k : Side := ⟨i,h⟩
      have z := congrArg Fin.val (congrFun (congrArg Prod.fst e) k)
      change (x.val i+T).toNat=(y.val i+T).toNat at z
      have hx := height x.val x.property i
      have hy := height y.val y.property i
      omega
    have re := difference (a:=a) other
    have upper : ‖eval a x.val-eval a y.val‖≤2*H := by
      calc
        _ ≤ ‖eval a x.val-v‖+‖eval a y.val-v‖ := by simpa [dist_eq_norm] using dist_triangle_right (eval a x.val) (eval a y.val) v
        _ ≤ _ := by linarith [thin x.val x.property,thin y.val y.property]
    rw [re,norm_mul,←Int.cast_sub,Complex.norm_intCast] at upper
    have coord : (x.val j-y.val j).natAbs≤R := by
      have h : c*|((x.val j-y.val j:ℤ):ℝ)|≤c*R := (mul_le_mul_of_nonneg_right slope (abs_nonneg _)).trans (upper.trans wid)
      have can := (mul_le_mul_iff_right₀ cp).1 h
      apply Nat.cast_le (α:=ℝ) |>.1
      simpa only [Nat.cast_natAbs,Int.cast_abs] using can
    have dvd : ((R+1:ℕ):ℤ)∣x.val j-y.val j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      rw [Int.cast_sub,sub_eq_zero];exact congrArg Prod.snd e
    have ax : x.val j=y.val j := by
      by_contra ne
      have h := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 ne)) (Int.natAbs_dvd_natAbs.2 dvd)
      simp only [Int.natAbs_natCast] at h;omega
    exact Subtype.ext (funext (fun i => if h : i=j then h ▸ ax else other i h))
  have sc : Fintype.card Side=2 := by
    change Fintype.card {i : Fin 3 // ¬i=j}=2
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq];decide
  simpa only [f,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,sc] using Fintype.card_le_of_injective f inj

set_option maxHeartbeats 800000 in
/-- Five-dimensional count of lattice vertices within a thickened trace
face. The large coefficient index can vary with the first vector. -/
theorem pairs (U : Finset (Vec×Vec)) (T R : ℕ) (v : ℂ) (a : Vec→V3 ℂ) {c H : ℝ} (cp : 0<c)
    (wid : 2*H≤c*R) (slope : ∀ x∈U.image Prod.fst,∃ j,c≤‖a x j‖)
    (height : ∀ p∈U,∀ i,(p.1 i).natAbs≤T ∧ (p.2 i).natAbs≤T)
    (thin : ∀ p∈U,‖eval (a p.1) p.2-v‖≤H) : U.card≤(2*T+1)^5*(R+1) := by
  classical
  let F := U.image Prod.fst
  have size : F.card≤(2*T+1)^3 := by
    let f (x : F) (i : Fin 3) : Fin (2*T+1) := ⟨(x.val i+T).toNat,by
      obtain ⟨p,hp,e⟩ := mem_image.1 x.property
      have b := (height p hp i).1
      change p.1=x.val at e;rw [e] at b;omega⟩
    have inj : Function.Injective f := by
      intro x y h;apply Subtype.ext;funext i
      have b := congrArg Fin.val (congrFun h i)
      obtain ⟨p,hp,ep⟩ := mem_image.1 x.property
      obtain ⟨q,hq,eq⟩ := mem_image.1 y.property
      have bx := (height p hp i).1
      have by' := (height q hq i).1
      change p.1=x.val at ep;change q.1=y.val at eq;rw [ep] at bx;rw [eq] at by'
      change (x.val i+T).toNat=(y.val i+T).toNat at b;omega
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
  calc
    _ = ∑ x ∈ F,(U.filter (fun p => p.1=x)).card := by
      rw [sum_card_fiberwise_eq_card_filter U F Prod.fst,filter_eq_self.2 (fun p hp => mem_image_of_mem _ hp)]
    _ ≤ ∑ _x ∈ F,(2*T+1)^2*(R+1) := by
      apply sum_le_sum
      intro x hx
      let S := U.filter (fun p => p.1=x)
      let P := S.image Prod.snd
      obtain ⟨j,jb⟩ := slope x hx
      have good (y) (hy : y∈P) : (x,y)∈U := by
        obtain ⟨⟨w,z⟩,hp,e⟩ := mem_image.1 hy
        obtain ⟨hu,rfl⟩ := mem_filter.1 hp
        simpa using e ▸ hu
      have inj : Set.InjOn Prod.snd (S:Set (Vec×Vec)) := by
        intro p hp q hq eq
        exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) eq
      rw [←show P.card=S.card from card_image_of_injOn inj]
      exact strip P T R (a x) j cp jb wid v (fun y hy i => (height _ (good y hy) i).2) (fun y hy => thin _ (good y hy))
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];calc
                  _ ≤ (2*T+1)^3*((2*T+1)^2*(R+1)) := Nat.mul_le_mul_right _ size
                  _ = _ := by ring

#print axioms pairs
end ThreeCubesResearch.HBMTranslatedLinearFace
