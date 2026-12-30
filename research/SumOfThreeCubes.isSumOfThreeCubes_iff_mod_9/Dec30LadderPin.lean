import Dec30LadderLoss

/-! Short gradients and tangency for any growth excess below two fifths. -/
namespace ThreeCubesResearch.Ladder

open Switch Stride FX.Mesh Seven RootBarrier

variable {q E a b : ℕ} {n D : ℤ} {A X v : Vec} {T : ℕ → Vec}

def Frozen (b : ℕ) (D : ℤ) (A : Vec) (T : ℕ → Vec) :=
  ∀ Z : ℤ, 0≤ Z → ∃ N : ℕ, ∀ q : ℕ, N≤ q → ∀ v,
    Seven.parallel q v (T q) → sz v^(10*b)≤ Z*(q:ℤ)^(6*b+1) → dot v (D • T q-A)=0

theorem freeze (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b) :
    Frozen b D A T := by
  obtain ⟨C,N,h⟩ := s
  intro Z pz
  obtain ⟨L,hL⟩ := logarithmic (((18:ℤ)^(10*b)*Z)^b*C^(10*b)) (3*(|D| +sz A)) E ((10*b)*(a+b))
  refine ⟨L+N+C.natAbs+Z.natAbs+1,fun q l v u bv => ?_⟩
  have qp : 0< q := by omega
  have e := f.pos
  have sv := cheap (q:=(q:ℤ)) (by omega) (by omega) (by omega) (by omega) bv
  have st := cheap (q:=(q:ℤ)) (by omega) (by omega) (by omega) (by omega) (h q (by omega))
  obtain ⟨J,hj,w⟩ := hL q (by omega)
  by_contra ne
  have ap (i : ℕ) (_ : i≤ J) : anchored D A T (1+2*E*J+i*E) := by
    rw [show 1+2*E*J+i*E=1+E*(2*J+i) by ring]
    exact f.close _
  obtain ⟨r,pr,y,z⟩ := multiple f.row qp u (a:=1+2*E*J)
    (by omega) e (by omega) ap ne ((window qp sv st).trans_lt hj)
  have br : r≤1+3*E*J := y.trans_eq (by ring)
  have qr := h (q*r) ((by omega : N< q).trans_le (Nat.le_mul_of_pos_right _ pr))
  rw [Nat.cast_mul] at qr
  exact (w r br).not_ge (power_loss (by positivity) (sz_nonneg _) pz rate bv z qr)

#print axioms freeze

variable {p : ℕ}

theorem tangent (f : Fixed n D A E T) (bad : Bad D A E p) (h : Frozen b D A T) :
    ∃ N : ℕ, ∀ B : ℕ, N≤ B → ∀ e : ℕ, B=p^e → Contact n D A (T (multipleAt E B)) B := by
  have gnn := sz_nonneg (Grad A)
  obtain ⟨M,H⟩ := h (sz (Grad A)^(10*b)) (by positivity)
  refine ⟨M+1,?_⟩
  intro B l e eq
  have bp : 0< B := by omega
  let q := multipleAt E B
  have ep := f.pos
  have qp : 0< q := by unfold q multipleAt;positivity
  have lb : B≤ q := Nat.le_mul_of_pos_left _ (by omega : 0<1+E*B)
  have ub : (B:ℤ)^2≤(q:ℤ) := by
    have u := Nat.le_mul_of_pos_left B ep
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right B (show B≤1+E*B by omega)
  refine ⟨f.level,?_,?_,bad.localCoprime eq _ bad.pa,?_,bad.nc⟩
  · let v := (B:ℤ) • Grad A
    have right : ∀ i, (B:ℤ)∣v i-0*(T q i)^2 := fun i => by simp [v]
    have co : IsCoprime (↑(1+E*B:ℕ):ℤ) (B:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm E]
      exact (step_coprime E B).symm
    have a : Seven.parallel q v (T q) :=
      f.parallel bp (by omega) ⟨B,rfl⟩ co (k:=(B:ℤ)) (fun i => by simp [v,Grad]) right
        (fun i => by simp [q,multipleAt])
    have d : sz v^(10*b)≤ sz (Grad A)^(10*b)*(q:ℤ)^(6*b+1) := by
      unfold v
      rw [sc_sz,abs_of_pos (by positivity : 0<(B:ℤ)),mul_comm,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (pow_le_pow_right₀ (by omega : 1≤(B:ℤ)) (by omega : (10*b)≤2*(6*b+1))).trans
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) ub _
    have g := H q (by omega) v a d
    rw [show dot v (D • T q-A)= -(B:ℤ)*polar (A-D • T q) A by simp [v,Grad,dot,polar];ring] at g
    exact (mul_eq_zero.mp g).resolve_left (by omega)
  · exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left B (1+E*B))).trans
      ((dvd_pow_self _ (by decide : 2≠0)).trans (f.row.precise q qp))
  · apply bad.localCoprime eq
    intro r
    have d := dvd_add r (dvd_mul_of_dvd_left bad.pd (T q 0))
    rw [sub_add_cancel] at d
    exact bad.pa d

#print axioms tangent

end ThreeCubesResearch.Ladder
