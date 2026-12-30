import Dec30NXDegree

/-! Evaluation in the six coordinates of an Eisenstein vector. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual MvPolynomial

set_option maxHeartbeats 2000000

section
variable {R S : Type*} [CommRing R] [CommRing S]

def pack (w : R) (t : Fin 6 → R) : Vec R :=
  ⟨t 0+w*t 1,t 2+w*t 3,t 4+w*t 5⟩

def vm (f : R →+* S) (p : Vec R) : Vec S := ⟨f p.r,f p.s,f p.t⟩

variable (f : R →+* S)

theorem vm_mul (n : R) (p q : Vec R) :
    vm f (mul n p q)=mul (f n) (vm f p) (vm f q) := by
  apply Vec.ext <;> simp [vm,mul]

theorem vm_block (n : R) (p q : Vec R) :
    vm f (block n p q)=block (f n) (vm f p) (vm f q) := by
  rw [block,vm_mul,block]
  congr 1
  apply Vec.ext <;> simp [vm,adj]

theorem vm_clip (w t x b d : R) (p : Vec R) :
    vm f (clip w t x b d p) = clip (f w) (f t) (f x) (f b) (f d) (vm f p) := by
  apply Vec.ext <;> simp [vm,clip]

theorem vm_visible (w t x b d n : R) (p q : Vec R) :
    f (visible w t x b d n p q) =
    visible (f w) (f t) (f x) (f b) (f d) (f n) (vm f p) (vm f q) := by
  have g (u v : Vec R) :
      f (gate w t u.r u.s u.t v.r v.s v.t) =
      gate (f w) (f t) (vm f u).r (vm f u).s (vm f u).t
        (vm f v).r (vm f v).s (vm f v).t := by simp [vm,gate]
  simp only [visible,g,vm_clip,vm_block]

end

def input (u : Fin 6 → ℤ) := pack FX.Unitary.W (fun i => (u i : Eis))

theorem pack_conj (u : Fin 6 → ℤ) :
    NormGrid.conj (input u) = pack (star FX.Unitary.W) (fun i => (u i : Eis)) := by
  apply Vec.ext <;> simp [NormGrid.conj,input,pack,_root_.mul_comm]

theorem input_full (v : Vec Eis) : ∃ u, input u = v := by
  refine ⟨![v.r.re,v.r.im,v.s.re,v.s.im,v.t.re,v.t.im],?_⟩
  apply Vec.ext <;> apply QuadraticAlgebra.ext <;>
    simp [input,pack,FX.Unitary.W,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

theorem degree_pack (w : Eis) : Degree (pack (C w) X) 1 := by
  have h (i j : Fin 6) : ((X i : Poly)+C w*X j).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_X _).le
    · exact (totalDegree_mul _ _).trans (by simp)
  exact ⟨h _ _,h _ _,h _ _⟩

noncomputable def multiplier (n : ℤ) (h : Vec Eis) (w : Eis) : Vec Poly :=
  mul (C (n:Eis)) (vm C h) (pack (C w) X)

theorem degree_multiplier (n : ℤ) (h : Vec Eis) (w : Eis) :
    Degree (multiplier n h w) 1 := by
  have h₁ : Degree (vm (C : Eis →+* Poly) h) 0 :=
    ⟨(totalDegree_C _).le,(totalDegree_C _).le,(totalDegree_C _).le⟩
  exact h₁.prod (degree_pack w) n

theorem eval_multiplier (n : ℤ) (h : Vec Eis) (w : Eis) (u : Fin 6 → Eis) :
    vm (eval u) (multiplier n h w) = mul (n:Eis) h (pack w u) := by
  rw [multiplier,vm_mul,eval_C]
  apply Vec.ext <;> simp [vm,mul,pack]

#print axioms vm_visible
#print axioms input_full
#print axioms degree_multiplier
#print axioms eval_multiplier

end ThreeCubesResearch.NX
