import Dec27CRHessianNorm

/-! The converse map uses the norm of (D H + l)/(D H + r). -/
namespace ThreeCubesResearch.CRHessian.Fiber

open NormGrid
variable {n : ℚ}

theorem solve_mul (D S : E) (p : N n D ≠ 0) :
    ∃ T : E, mul n D T=S := by
  refine ⟨mul n (sc (1/N n D) S) (adj n D),?_⟩
  rw [NormGrid.mul_comm,adj_cancel]
  apply Vec.ext <;> simp only [sc] <;> field_simp

theorem norm_implies_trace (hn : ∀ b : ℚ, b^3≠n) (D : E) (l r : ℚ)
    (e : N n D=l*r) (p : N n D≠0)
    (h : NN n l) : ∃ H : E, N n H=tr (mul n D H)+(l+r) := by
  have p' : l*r≠0 := e ▸ p
  have pl := left_ne_zero_of_mul p'
  have pr := right_ne_zero_of_mul p'
  by_cases same : l=r
  · subst r
    obtain ⟨H,hH⟩ := solve_mul D ⟨-l,0,0⟩ p
    refine ⟨H,?_⟩
    have hh := congrArg (N n) hH
    rw [NormGrid.norm_mul,e] at hh
    rw [hH]
    apply mul_left_cancel₀ p'
    simp only [tr]
    have id : N n (⟨-l,0,0⟩ : E)=(-l)^3 := by simp [N]
    rw [id] at hh
    linear_combination hh
  have h0 : NN n (l/r) := by
    have q := (h.prod h).quot (show NN n (l*r) from ⟨D,e⟩) p'
    rwa [show l*l/(l*r)=l/r by field_simp] at q
  obtain ⟨V,hV⟩ := h0
  have rv : r*N n V=l := by rw [hV];field_simp
  have pn : N n (add V (-1))≠0 := by
    intro eq
    have bad := vanishing hn _ eq
    have br : V.r+(-1)=0 := congrArg Vec.r bad
    have bs : V.s=0 := congrArg Vec.s bad
    have bt : V.t=0 := congrArg Vec.t bad
    have nv : N n V=1 := by simp [N,bs,bt,show V.r=1 by linarith]
    rw [nv,mul_one] at rv
    exact same rv.symm
  obtain ⟨T,hT⟩ := solve_mul (add V (-1)) ⟨l-r,0,0⟩ pn
  obtain ⟨H,hH⟩ := solve_mul D (add T (-r)) p
  have hr : add (mul n D H) r=T := by
    rw [hH]
    apply Vec.ext <;> simp [add]
  have hl : add (mul n D H) l=mul n V T := by
    rw [hH]
    have key : mul n V T=add T (l-r) := by
      calc
        _ = ⟨T.r+(mul n (add V (-1)) T).r,T.s+(mul n (add V (-1)) T).s,
          T.t+(mul n (add V (-1)) T).t⟩ := by
          apply Vec.ext <;> simp only [mul,add] <;> ring
        _ = _ := by rw [hT];simp [add]
    rw [key]
    apply Vec.ext <;> simp only [add]
    ring
  have z := norm_ratio D H l r e
  rw [hl,hr,NormGrid.norm_mul,←mul_assoc,rv,sub_self] at z
  have f := (mul_eq_zero.mp z.symm).resolve_left
    (mul_ne_zero p' (sub_ne_zero.mpr (Ne.symm same)))
  exact ⟨H,by linear_combination f⟩

theorem trace_iff_norm (hn : ∀ b : ℚ, b^3≠n) (D : E) (l r : ℚ)
    (e : N n D=l*r) (p : N n D≠0) :
    (∃ H : E, N n H=tr (mul n D H)+(l+r)) ↔ NN n l :=
  ⟨fun ⟨H,hH⟩ => trace_implies_norm hn D H l r e p hH,
   norm_implies_trace hn D l r e p⟩

#print axioms solve_mul
#print axioms norm_implies_trace
#print axioms trace_iff_norm
end ThreeCubesResearch.CRHessian.Fiber
