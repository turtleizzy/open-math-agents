import Dec30NXPrimitive

/-! Every ordered noncube solution can use a primitive flag. The multiplier norm only decreases. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

theorem smaller {p q d : Eis} (hd : d≠0) (h : d^2*q=star d*p) :
    d.norm*q.norm=p.norm := by
  apply Int.cast_injective (α:=Eis)
  rw [Int.cast_mul,norm_eis,norm_eis,norm_eis]
  have g := congrArg star h
  simp only [star_mul,star_pow,star_star] at g
  apply mul_left_cancel₀ (mul_ne_zero hd (star_ne_zero.mpr hd))
  linear_combination star q*(star d)^2*h+star d*p*g

theorem primitive_flag {w : Vec Eis} {d p : Eis} {x y z : ℤ} (hd : d≠0)
    (hw : Primitive w)
    (h : let v := sc d w
         Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) x y z p) :
    ∃ q : Eis, d^2*q=star d*p ∧
      Edge W (star W) w.r w.s w.t (star w.r) (star w.s) (star w.t) x y z q := by
  obtain ⟨l,hl⟩ := hw
  let u := cross w (move W (star W) w (liftInts ⟨x,y,z⟩))
  have h₁ : d^2*u.r=star d*p*(dual w).r := by
    have e := h.f
    simp only [sc,star_mul] at e
    simp only [u,cross,move,dual,liftInts]
    linear_combination e
  have h₂ : d^2*u.s=star d*p*(dual w).s := by
    have e := h.g
    simp only [sc,star_mul] at e
    simp only [u,cross,move,dual,liftInts]
    linear_combination e
  have h₃ : d^2*u.t=star d*p*(dual w).t := by
    have e := h.h
    simp only [sc,star_mul] at e
    simp only [u,cross,move,dual,liftInts]
    linear_combination e
  have e : d^2*dot l u=star d*p := by
    simp only [dot] at hl ⊢
    linear_combination l.r*h₁+l.s*h₂+l.t*h₃+star d*p*hl
  refine ⟨dot l u,e,edge_iff.mpr ?_⟩
  change u=sc (dot l u) (dual w)
  apply Vec.ext <;> apply mul_left_cancel₀ (pow_ne_zero 2 hd) <;> simp only [sc]
  · linear_combination h₁-(dual w).r*e
  · linear_combination h₂-(dual w).s*e
  · linear_combination h₃-(dual w).t*e

def phaseBound (n : ℤ) (u : SmallGrid) : ℤ :=
  twistBound n*(N (n:Eis) (seed u)).norm

def bounded (n : ℤ) (p : Eis) := ∃ u : SmallGrid, p.norm ≤ phaseBound n u

theorem bound_norm {n : ℤ} {q p d : Eis} {u : SmallGrid} (hd : d≠0)
    (hq : q.norm ≤ twistBound n) (h : d^2*p=star d*phase n q u) :
    bounded n p := by
  have eq : (phase n q u).norm=q.norm*(N (n:Eis) (seed u)).norm := by
    apply Int.cast_injective (α:=Eis)
    rw [Int.cast_mul,norm_eis,norm_eis,norm_eis,phase,star_mul,star_star]
    ring
  refine ⟨u,?_⟩
  calc
    p.norm = 1*p.norm := (one_mul _).symm
    _ ≤ d.norm*p.norm := mul_le_mul_of_nonneg_right (norm_pos hd) (norm_nonneg _)
    _ = (phase n q u).norm := smaller hd h
    _ ≤ phaseBound n u := by
      rw [eq]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

theorem primitive_lift {n x y z : ℤ} (hn : ¬∃ c : ℤ, c^3=n) (eq : x^3+y^3+z^3=n) :
    ∃ (p : Eis) (v : Vec Eis),
      bounded n p ∧ zeroLine v ∧ Primitive v ∧ denominator v≠0 ∧
      triples v p = sc (denominator v) ⟨x,y,z⟩ := by
  obtain ⟨q,u,v,hq,hm,h,g⟩ := flagged hn eq
  rw [modulus_formula] at hm
  have e : denominator v≠0 := Int.cast_ne_zero.mp hm
  obtain ⟨d,w,hd,hw,rfl⟩ := factor e
  obtain ⟨p,hp,he⟩ := primitive_flag hd hw g
  have hh := primitive_iso hd h
  exact ⟨p,w,bound_norm hd hq hp,hh,hw,active e,cleared hh he⟩

#print axioms smaller
#print axioms primitive_flag
#print axioms bound_norm
#print axioms primitive_lift

end ThreeCubesResearch.NX
