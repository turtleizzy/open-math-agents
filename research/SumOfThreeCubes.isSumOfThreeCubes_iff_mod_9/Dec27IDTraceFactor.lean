import Dec27IDTraceHigh

/-! An integral factorization at the trace coordinate. -/
namespace ThreeCubesResearch.IDTrace

structure Row (n d P R x : ℤ) : Prop where
  Ppos : 0<P
  order : P<R
  div : d*R=3*P^2+3*P+1
  trace : (3*P+1)*R*x=P+3*P^2+3*P^3-3*n*R^3

variable {m n x d P R A B : ℤ}

theorem large (hm : 0 < m) (H : ℤ) :
    ∃ d P R x, Row (3*m) d P R x ∧ x≡m [ZMOD 3] ∧ m∣x ∧
      0< -x ∧ H< -x := by
  let n := 3*m
  have hn : 0<n := by dsimp [n];positivity
  have h3 : 3∣n := dvd_mul_right _ _
  obtain ⟨a,b,c,e,s,ha⟩ := arbitrarily_large (v:=n^3*n) (f:=n) (h:=n^3)
    (2*H.natAbs) (by positivity) hn (by positivity) (by ring) (dvd_mul_of_dvd_right h3 _)
  obtain ⟨p,d,t⟩ := backward hn (by decide : (0:ℤ)<1) (one_mul n) h3 s
  obtain ⟨r,hr⟩ := t.root
  replace hr := hr.symm
  obtain ⟨z,hz⟩ := t.slope hr
  obtain ⟨hp0,hp,hpr⟩ := t.ranked hr
  have hd := t.pos_left.1
  have hl := t.large (by omega) hr hz
  have he : 3*n∣n^3*n := mul_dvd_mul (dvd_pow h3 (by decide : 3≠0)) (dvd_refl _)
  have hz3 := t.residue h3 (s.rp.of_dvd he) hr hz hn
  have hdz := t.mid
  have hz0 : 0< -z := by omega
  obtain ⟨P,hP⟩ := (t.rp.of_dvd h3).symm.dvd
  obtain ⟨i,hi⟩ := (t.rd.of_dvd h3).symm.dvd
  have ep : p=3*P+1 := by omega
  have er : 3∣r := ⟨3*P^2+3*P+1-i*r,by linear_combination hr-r*hi+(p+3*P+2)*hP⟩
  obtain ⟨R,hR⟩ := er
  have ht := trace hr hz
  rw [ep,hR] at hr ht
  unfold n at ht
  refine ⟨d,P,R,m*z,⟨by omega,by omega,?_,?_⟩,by simpa using hz3.mul_left m,dvd_mul_right _ _,?_,?_⟩
  · apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hr
  · apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination ht
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hz0.le,show H< -z by omega]

theorem Row.factor (h : Row n d P R x) (hx : 0< -x) :
    ∃ A B, 0<A ∧ IsCoprime A R ∧ n-x^3=A*B ∧ 3*A=P-x*R ∧
      (3*P+1)*A=n*R^3-P^3 ∧ 4*B*R^3=(3*P+2)^2+3*(P+2*x*R)^2 := by
  let A := P*R*x-P^2-P^3+n*R^3
  have hA : 3*A=P-x*R := by unfold A;linear_combination h.trace
  have hp := h.Ppos
  have hr := h.order
  have h0 : 0<A := by nlinarith [mul_pos hx (hp.trans hr)]
  have hco : IsCoprime A R :=
    ⟨-9*(P+1),d-3*x*(P+1),by linear_combination h.div-3*(P+1)*hA⟩
  have he : (3*P+1)*A=n*R^3-P^3 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination (3*P+1)*hA-h.trace
  let T := 3*P+1+3*(P^2+P*x*R+x^2*R^2)
  have hf : (n-x^3)*R^3=A*T := by
    unfold T
    linear_combination -he-(P^2+P*x*R+x^2*R^2)*hA
  obtain ⟨B,hB⟩ := (hco.pow_right (n:=3)).dvd_of_dvd_mul_right (show A∣(n-x^3)*R^3 from ⟨_,hf⟩)
  have hb : B*R^3=T := by
    apply mul_left_cancel₀ h0.ne'
    rw [←mul_assoc,←hB,hf]
  refine ⟨A,B,h0,hco,hB,hA,he,?_⟩
  unfold T at hb
  linear_combination 4*hb

#print axioms large
#print axioms Row.factor
end ThreeCubesResearch.IDTrace
