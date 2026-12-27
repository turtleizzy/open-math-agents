import Dec27MxDivide

/-! Simultaneously carry a rational row to an integral one at exactly
the prescribed determinant. -/
namespace ThreeCubesResearch.GUCone.Approx

variable {n D N b c U V Z R W H : ℤ}

def modulus (N b c : ℤ) := c*(3*(b*N))

theorem support_modulus (h3 : 3∣N) (hb : Supported N b) (hc : Supported N c) :
    Supported N (modulus N b c) :=
  hc.mul ((support_factor h3).mul (hb.mul (support_self N)))

structure IntegralRow (n N D Z R W H b B : ℤ) where
  p : ℤ
  q : ℤ
  z : ℤ
  r : ℤ
  v : ℤ
  h : ℤ
  prime : Inert p
  large : B < |p|
  away : IsCoprime N p
  row : Flex n (b*p) q z r v
  norm : b*p*h=Norm (z+r) z v
  zmod : D*z≡Z [ZMOD N]
  rmod : D*r≡R [ZMOD N]
  vmod : D^2*v≡W [ZMOD N]
  hmod : D*h≡H [ZMOD N]
  clean : Clean N ((n+3*(b*p))^2-q^3) z

theorem resolve (hN : N≠0) (h3 : 3∣N) (hn : n≠0)
    (hd : IsCoprime N D) (nb : b≠0) (nc : c≠0)
    (hb : Supported N b) (hc : Supported N c)
    (hu : IsCoprime N U) (hv : IsCoprime N V)
    (o : Flex (D^3*n) (b*U) (c*V) Z R W)
    (oh : b*U*H=Norm (Z+R) Z W) (B : ℤ) :
    Nonempty (IntegralRow n N D Z R W H b B) := by
  let L := modulus N b c
  have sL : Supported N L := support_modulus h3 hb hc
  have s1 : Supported N (b*N) := hb.mul (support_self N)
  have s2 : Supported N (3*(b*N)) := (support_factor h3).mul s1
  have hL : L≠0 := mul_ne_zero nc (mul_ne_zero (by decide) (mul_ne_zero nb hN))
  have dL : 3*(b*N)∣L := dvd_mul_left _ _
  have d2 : b*N∣3*(b*N) := dvd_mul_left _ _
  have d1 : N∣b*N := dvd_mul_left _ _
  have dN : N∣L := d1.trans (d2.trans dL)
  have cD := sL hd
  obtain ⟨u,cu,eu⟩ := unit_res (cD.pow_right (n:=3)) (sL hu)
  obtain ⟨v,cv,ev⟩ := unit_res (cD.pow_right (n:=2)) (sL hv)
  obtain ⟨P,Q,w,ch⟩ := choose hL (h3.trans dN) hn b nc cu cv B
  obtain ⟨i,hi⟩ := inverse_mod cD
  obtain ⟨z,hz,hp,hq,cl⟩ := ch.patch (i*Z)
  have ez : D*z ≡ Z [ZMOD L] := by
    refine (hz.mul_left _).trans ?_
    rw [←mul_assoc]
    simpa only [one_mul] using hi.mul_right Z
  have ek : D^3*(b*P) ≡ b*U [ZMOD L] := by
    rw [mul_left_comm]
    exact (((ch.uvP.mul_left _).trans eu).mul_left b)
  have eq : D^2*(c*Q) ≡ c*V [ZMOD L] := by
    rw [mul_left_comm]
    exact (((ch.uvQ.mul_left _).trans ev).mul_left c)
  have mp := coprime_factor ch.mp dN
  have mq := coprime_factor ch.mq dN
  obtain ⟨r,er,hr⟩ := divide nc (s2 hv) (hc mq)
    ((hc hd).pow_right.mul_right (hc hd)) hq eq (first_mod o ez ek)
  obtain ⟨y,ey,hy⟩ := divide_three (h3.trans d1) (s1 hd)
    (second_mod o (ez.of_dvd dL) hr (eq.of_dvd dL))
  have row : Flex n (b*P) (c*Q) z r y := ⟨er,ey⟩
  have hnP := row.norm_dvd (dvd_mul_left _ _) (coprime_factor mp h3).symm
    ((hc mp).symm.mul_right ch.pq) ch.cubic hp ch.direction
  have ez1 := ez.of_dvd (d2.trans dL)
  have er1 := hr.of_dvd d2
  obtain ⟨h,eh,hh⟩ := divide nb hu (hb mp) ((hb hd).pow_right.mul_right (hb hd))
    hnP (ek.of_dvd (d2.trans dL)) (norm_mod oh ez1 er1 hy)
  exact ⟨⟨P,c*Q,z,r,y,h,ch.primeP,ch.sizeP,mp,row,eh,ez1.of_dvd d1,
    er1.of_dvd d1,hy.of_dvd d1,hh,fun d h => cl d (sL h)⟩⟩

#print axioms resolve
end ThreeCubesResearch.GUCone.Approx
