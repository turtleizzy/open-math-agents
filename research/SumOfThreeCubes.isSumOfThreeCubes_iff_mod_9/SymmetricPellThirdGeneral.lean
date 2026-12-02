import SymmetricPellThird

/-! Nonunit third numerators in the rational repeated-coordinate seed. The
necessary divisibility condition for an integral specialization is a finite
condition on a Pell unit, and it persists for arbitrarily large units. -/

namespace ThreeCubesResearch.SymmetricPellThirdGeneral

def level (a b : ℤ) := 2*a^3+b^3
def disc (a b : ℤ) := 3*(4*a^6-b^6)
def scale (a b : ℤ) := 4*a^3*(a^3+b^3)
def thirdNum (a b t : ℤ) := level a b*(1+3*scale a b*t^2)
def denom (a b t : ℤ) := 6*a^2*b^3*t
def left (a b l t : ℤ) :=
  3*b^3*t*(level a b-thirdNum a b t)+(thirdNum a b t-b^3)*l
def right (a b l t : ℤ) :=
  3*b^3*t*(level a b-thirdNum a b t)-(thirdNum a b t-b^3)*l

theorem identity {a b l t : ℤ} (unit : l^2-disc a b*t^2=1) :
    (left a b l t)^3+(right a b l t)^3+(6*a^2*b*t*thirdNum a b t)^3=
    level a b*(denom a b t)^3 := by
  unfold left right denom
  let C := 18*b^3*t*(level a b-thirdNum a b t)*(thirdNum a b t-b^3)^2
  have aux := congrArg (C*·) unit
  dsimp [C,thirdNum,level,scale,disc] at *
  linear_combination aux

/-- The numerator of the scaled third coordinate is a unit-square
multiple of n*d² modulo b². -/
theorem third_congruence {a b l t : ℤ} (unit : l^2-disc a b*t^2=1) :
    1+3*scale a b*t^2-l^2=3*b^3*(4*a^3+b^3)*t^2 := by
  unfold disc at unit;unfold scale;linear_combination -unit

theorem criterion {a b n d l t : ℤ} (unit : l^2-disc a b*t^2=1) :
    (b^2∣n*d^2*(1+3*scale a b*t^2)) ↔ b^2∣n*d^2*l^2 := by
  have eq := third_congruence unit
  have diff : b^2∣n*d^2*(1+3*scale a b*t^2)-n*d^2*l^2 :=
    ⟨3*n*d^2*b*(4*a^3+b^3)*t^2,by linear_combination n*d^2*eq⟩
  exact ⟨fun left => by simpa using dvd_sub left diff,fun right => by simpa using dvd_add diff right⟩

/-- One successful pair of positive Pell coordinates can be extended to
arbitrarily large pairs satisfying the same divisibility condition. -/
theorem large_units {a b n d l t : ℤ} (an : a≠0) (bn : b≠0) (ab : a^2≠b^2)
    (pos : 0<disc a b) (lp : 0<l) (tp : 0<t) (unit : l^2-disc a b*t^2=1)
    (res : b^2∣n*d^2*l^2) (bound : ℤ) :
    ∃ L T : ℤ, 0<T ∧ bound<T ∧ L^2-disc a b*T^2=1 ∧ b^2∣n*d^2*L^2 := by
  let m := b^2*(|bound|+1)
  have bp := sq_pos_of_ne_zero bn
  have mp : 0<m := by dsimp [m];positivity
  have ns : ¬IsSquare (disc a b*m^2) := SymmetricPellThird.nonsquare an bn mp.ne' ab
  obtain ⟨v,vx,vy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (mul_pos pos (sq_pos_of_pos mp)) ns
  have ve := v.prop
  let L := l*v.x+disc a b*t*(m*v.y)
  let T := l*(m*v.y)+t*v.x
  have ve' : v.x^2-disc a b*(m*v.y)^2=1 := by linear_combination ve
  have norm : L^2-disc a b*T^2=1 := by
    dsimp [L,T]
    linear_combination (v.x^2-disc a b*(m*v.y)^2)*unit+ve'
  have vxp : 0<v.x := by omega
  have tpos : 0<T := by dsimp [T];positivity
  have mgt : bound<m := by
    have le := mul_le_mul_of_nonneg_right (show 1≤b^2 by omega) (show 0≤|bound|+1 by positivity)
    dsimp [m];linarith [le_abs_self bound]
  have large := mul_le_mul_of_nonneg_left (show 1≤v.y by omega) mp.le
  have large' := mul_le_mul_of_nonneg_right (show 1≤l by omega) (show 0≤m*v.y by positivity)
  obtain ⟨w,ww⟩ := res
  refine ⟨L,T,tpos,by dsimp [T];nlinarith [mul_pos tp vxp],norm,?_⟩
  refine ⟨w*v.x^2+n*d^2*(disc a b*t*((|bound|+1)*v.y))*(2*l*v.x+disc a b*t*(m*v.y)),?_⟩
  dsimp [L,m];linear_combination v.x^2*ww

/-- Sufficient data for unbounded integral third coordinates at one target.
The symmetric source coordinates may all be nonintegral. -/
theorem unbounded_thirds {a b n d l t : ℤ} (an : a≠0) (bn : b≠0) (ab : a^2≠b^2)
    (np : 0<n) (dp : 0<d) (sp : 0<scale a b) (pos : 0<disc a b)
    (seed : level a b=n*d^3) (lp : 0<l) (tp : 0<t) (unit : l^2-disc a b*t^2=1)
    (res : b^2∣n*d^2*l^2) (bound : ℤ) :
    ∃ (z : ℤ) (x y : ℚ), bound<z ∧ x^3+y^3+(z:ℚ)^3=n := by
  obtain ⟨L,T,Tp,hT,hU,hD⟩ := large_units an bn ab pos lp tp unit res (b^2*bound)
  obtain ⟨z,hz⟩ := (criterion hU).2 hD
  have bp := sq_pos_of_ne_zero bn
  have big : bound<z := by
    have t2 : T≤T^2 := by nlinarith [mul_nonneg Tp.le (show 0≤T-1 by omega)]
    have one : 1≤3*scale a b := by omega
    have large := mul_le_mul_of_nonneg_right one (sq_nonneg T)
    have nd : 0<n*d^2 := by positivity
    have final := mul_le_mul_of_nonneg_right (show 1≤n*d^2 by omega)
      (show 0≤1+3*scale a b*T^2 by positivity)
    apply lt_of_mul_lt_mul_left (a:=b^2) _ bp.le
    linarith
  let D := denom a b T*d
  have dn : D≠0 := by dsimp [D,denom];exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by decide) (pow_ne_zero _ an)) (pow_ne_zero _ bn)) Tp.ne') dp.ne'
  have dd : (D:ℚ)≠0 := by exact_mod_cast dn
  have zz : thirdNum a b T=d*b^2*z := by
    unfold thirdNum;rw [seed];linear_combination d*hz
  have eq : (left a b L T)^3+(right a b L T)^3+D^3*z^3=D^3*n := by
    have E := identity hU
    rw [zz,seed] at E
    dsimp [D,denom] at *;linear_combination E
  refine ⟨z,(left a b L T:ℚ)/D,(right a b L T:ℚ)/D,big,?_⟩
  field_simp
  exact_mod_cast eq

/-- A numerator other than a unit in the rational seed (71,71,-13)/5.
The Pell unit is obtained after 3474 continued-fraction steps. -/
theorem example_5709 (B : ℤ) :
    ∃ (z : ℤ) (x y : ℚ), B<z ∧ x^3+y^3+(z:ℚ)^3=5709 := by
  let l : ℤ := 0x21b50a98bf66ad62c5825a8cb2b7ee3181fa6ab8abeee677f306cf6fb58b418f8279f3ed22ce041ea5d0e1c9e14ccaf62a8caf1aed10e26a08b0ac668d116e16f68d721bde7dd04a62477bd829059fc269d43ddc4dc096cc204baeb78f8c1db0cf77bba74605375056d5b27bd852a141fd2f8f6eac69a5b8905d079338793a43af53efaef68f8b329f565d0526e05f175cf7649594d434c41a55e6012145128c1bf6eba02db078d9afaa398310fe5f0ea86a019c7117f5e559208de477dc4d3606186ba0ebdddafe81e7a64cd623d5ae56c8b6ea812a49916f0cf03fae67195ab0d5bf559b43e02910defcccaee4652fc529de74537dc7bf0d722ef85d0bddb5d56a8c872a738cde079bcd62d57211e025546b104302668b056363feb9cd9d73584bd4ec20234d406644da172d4d2f1dc018d218f34596c6d9708ac0ac640dd2de45e6271aa839b5658e3bcf94a19e152484e4e9e3fcb249addab79ae245d5ea5c592106d4a4d094c81fd5219e07a4b949450676a207ce574e0fbd0026b6440fcfb2a2c4b827eff650e0fb9c9cee0aaf954c7a78bd6f9dce823f5ce764bcd0b7fde3be838eeb9b14543cf98b4cd53683f46fbe3b99f18653c7ace56d90ed6d207d0ebcfcda03b236a56e4e3caf080d1acc57bce9e5492339a2b3dc61818973f36d6db69d3b60f05833913e1223800e61e6bdc89eba483048b6b329fd691f161f4f9774450c0d0ed43b2bcb21119253e25915a59b423ac72537d2d872e79a834acd395bf4aef7460803d13d8249870ebad1b7f0831eed6d08fdf5c25827c6c2795ab3c5200a9801f60dcdfedbdb9fb0d86070f44c9123ed6ad95919b671520113759429cbfff169349c78f49f988941660d71e454f5d0529a132d318776b12446cf7e942a12e1606948c7c66eab8fced3c4ec33f55bff3fe88869409121bdafc787a6cf0ee6859acb2045cd5a250dedf6ad3986ad1a1d991b92c686c8ef7a00f7d04fdfb276804d070f4c9fc8504e0e672707b685279a2ac9a1b6d9541f689c683f6ed0b20a7d7f4e457148c103d552bbb3637f1107881
  let t : ℤ := 0x1c81ea6ac5724bcba67d4e9a512933ae2d6e744ae23fdec0fd4708ee7c3e1ed3e338eb7861ec4731c0b4320728f1ff92cdb3cd75fbe7cf292017b029e08dfbbac787768a7132f0ff8006e2078f55980bb4735c0ad01adcfc5e44a5110ed1ddb10a8592649c7175db9b7ec6d32607cbae745cf895f0b8ac90a9fa2b982b29dd014a81c37aeb7ddf5f52866da76d1654fe7d21cb7984840143724c9a77adab66ac32e79e42d7e1e4317354ed1e7d0abe77b04ec7eee93bea4a47ed346890669c8c38b540cd268db0c5e19e5dcda67800132e7115dd489614c210355ca0c1dd1892a13c67d79c58e296bf6b9ae3043db812e6b842f41ae541b43e66b04a19ff92fc723653361345e84f19902aa0bdd9664f740ad34e55a97edad09f8c0dde91229847ea134915da58f38690281acec06747353695db39883caf13ce2787c6eb9939aa9c7935f86178b5ad77a369b76f0b72c4ed16bba2fbeb855a6ce2d94dd224873a43a1b7fac8af69ac6761b854cb207ccf1c5c47b84003a478c8b7eca3489d7d161fb6b4dffae3147c61eba91c2f5e199ffc949f77b9dc48918c0b62b3ae826127cd0f97151948ad2350bd8db3857ba3d4e1eb3fd3104100b8f0e498715f08cdcaa0a07f1704e5f643fffcd011820882673acbaedb3133b54be20eb0d0c89382c57eb4ece894ea0eae27b2bb50914ceb7e09faea9111712f97c01aa8af2581a181daf4a3f2ba75861006281e999dc573c45ce10d59914a8805117383a4ca5955f134e4cdd3ca41e85d96241c41aba33bba39d52ff7324ab080975ae98fa4be1619b1eb6bf5f403b668ae2612624ed014a46ff17fe175c03dd0f0772bfc58ebc7255caf84979322395db4c074e41516564e6f233940bd18194315e210db123ae39befb1edfbb1e5f21291291cafb7e5e3e703afcb3655c1629885011c2da37ed6ed2be3dda26940ed080d730f5b8d1f26668d0f8d3fd64f3bd63493765a497651500ccd4d491467563a87f1de763c9966c435c0cbef27c0b0fb3b75e44c0e12856a6b9a67c9274550a840c9c05a156770aef9dd70
  exact unbounded_thirds (a:=71) (b:=-13) (d:=5) (l:=l) (t:=t) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) B

end ThreeCubesResearch.SymmetricPellThirdGeneral
