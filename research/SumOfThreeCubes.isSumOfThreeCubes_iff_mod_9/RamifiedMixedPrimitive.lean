import RamifiedMixedSelector

/-! A two-square cancellation test on the full normalized input. Positive
solutions of the first square give entire infinite families in the second. -/

namespace ThreeCubesResearch.RamifiedMixedPrimitive
open RamifiedCancellation RamifiedMixedSelector

def residual (u d : ℤ) := d*(u^2-3*d*u+9*d^2)

def firstSquare (u d J : ℤ) := (2*u-3*d)^2+47*d^2=24*J^2

theorem first_iff (u d J : ℤ) : firstSquare u d J ↔ u^2-3*d*u+9*d^2=6*J^2-5*d^2 := by
  unfold firstSquare; constructor
  · intro h; have e : 4*((u^2-3*d*u+9*d^2)-(6*J^2-5*d^2))=0 := by linear_combination h
    linarith only [e]
  · intro h; linear_combination 4*h

/-- For a specified old triple both the new third coordinate and new pair
sum depend on the square parameter recovered from u and d. -/
theorem second_iff (u d w J : ℤ) :
    (∃ x y : ℤ, x+y=J+2*d ∧ core u d w=x^3+y^3+(w-J-d)^3) ↔
    ∃ v : ℤ, v≡J+2*d [ZMOD 2] ∧
    3*(J+2*d)*v^2=4*residual u d-(J+2*d)^3+(J+d)^3+3*(J+d)*(2*w-J-d)^2 := by
  have raw := prescribed_pair (residual u d) w (J+2*d) (-(J+d))
  rw [show w-J-d=w+(-(J+d)) by ring,show 2*w-J-d=2*w+(-(J+d)) by ring]
  change (∃ x y : ℤ, x+y=J+2*d ∧ w^3+residual u d=x^3+y^3+(w+(-(J+d)))^3) ↔ _
  rw [raw]
  constructor <;> rintro ⟨v,h,e⟩ <;> exact ⟨v,h,by linear_combination e⟩

def paramD (m k : ℤ) := m^2-6*k^2
def paramT (m k : ℤ) := k*(36*k-13*m)
def paramU (m k : ℤ) := -5*m^2+36*m*k-48*k^2

/-- A rational parametrization of the homogeneous first conic. -/
theorem parameterized (m k : ℤ) :
    firstSquare (paramU m k) (paramD m k) (paramT m k+3*paramD m k) := by
  unfold firstSquare paramU paramD paramT; ring

/-- Avoiding the finitely many bad prime divisors through k makes the old
slope and old pair-sum parameter coprime. -/
theorem parameters_coprime (m k : ℤ) (cop : IsCoprime m k) (k282 : 282∣k) :
    IsCoprime (paramU m k) (paramD m k) := by
  let d := paramD m k
  let u := paramU m k
  obtain ⟨a,b,eq⟩ := cop.pow_left (m:=2)
  have dk : IsCoprime d k := ⟨a,b+6*a*k,by dsimp [d,paramD]; linear_combination eq⟩
  have d282 : IsCoprime d 282 := dk.of_isCoprime_of_dvd_right k282
  obtain ⟨r,s,bez⟩ := d282.mul_right (dk.pow_right (n:=3))
  have id : 282*k^3=(6*m+13*k)*u+(30*m-151*k)*d := by dsimp [d,u,paramD,paramU]; ring
  exact ⟨s*(6*m+13*k),r+s*(30*m-151*k),by change _*u+_*d=1; linear_combination bez-s*id⟩

theorem old_pair_coprime {u d : ℤ} (cop : IsCoprime u d) (un : ¬3∣u) :
    IsCoprime (u+3*d) (6*d-u) := by
  let a := u+3*d
  have ad : IsCoprime a d := cop.add_mul_right_left 3
  have a3 : IsCoprime a 3 := ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2
    (show ¬3∣a by dsimp [a]; omega)).symm
  obtain ⟨r,s,eq⟩ := (a3.pow_right (n:=2)).mul_right ad
  exact ⟨r+s,s,by dsimp [a] at eq; linear_combination eq⟩

/-- For any positive solution of the first-square criterion on this residue
branch there are arbitrarily large positive w giving integral cancellation. -/
theorem unbounded_w {u d J : ℤ} (dp : 0<d) (jp : 3*d≤J) (d3 : d≡1 [ZMOD 3])
    (j3 : J≡0 [ZMOD 3]) (first : firstSquare u d J) (B : ℤ) : ∃ w x y : ℤ,
    B<w ∧ w≡2 [ZMOD 3] ∧ core u d w≡3 [ZMOD 9] ∧ x+y=J+2*d ∧
    core u d w=x^3+y^3+(w-J-d)^3 ∧
    27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3 := by
  let a := J+2*d
  let h := J+d
  let r := J-3*d
  let m := 3*|B|+4
  have ap : 0<a := by dsimp [a]; omega
  have hp : 0<h := by dsimp [h]; omega
  have jpos : 0<J := by omega
  have rp : 0≤r := by dsimp [r]; omega
  have mp : 0 < m := by dsimp [m]; positivity
  have mlarge : 2*B < m := by dsimp [m]; have := le_abs_self B; have := abs_nonneg B; omega
  have M3 : m≡1 [ZMOD 3] := by change (3*|B|+4)%3=1; omega
  have a3 : a≡2 [ZMOD 3] := by change J%3=0 at j3; change d%3=1 at d3; change (J+2*d)%3=2; omega
  have h3 : h≡1 [ZMOD 3] := by change J%3=0 at j3; change d%3=1 at d3; change (J+d)%3=1; omega
  have big3 : m^2*(a*h)≡2 [ZMOD 3] := (M3.pow 2).mul (a3.mul h3)
  obtain ⟨p,q,pp,qp,unit,p6,q6⟩ := unit_mod_six (show 0 < m^2*(a*h) by positivity) big3
  let Q := m*q
  let v := p*J+h*Q*r
  let rr := a*Q*J+p*r
  have rrbound : 2*B<rr := by
    have hi : 1≤a*q*J := by have := mul_pos (mul_pos ap qp) jpos; omega
    have e := mul_nonneg mp.le (show 0≤a*q*J-1 by omega)
    dsimp [rr,Q]; nlinarith only [e,mlarge,mul_nonneg (show 0≤p by omega) rp]
  have Q6 : Q≡0 [ZMOD 6] := by simpa [Q] using q6.mul_left m
  have v6 : v≡J [ZMOD 6] := by simpa [v] using (p6.mul (Int.ModEq.refl J)).add ((Q6.mul_left h).mul_right r)
  have rr6 : rr≡r [ZMOD 6] := by simpa [rr] using ((Q6.mul_left a).mul_right J).add (p6.mul (Int.ModEq.refl r))
  let w := (rr+h)/2
  have ww : 2*w-h=rr := by dsimp [w]; change rr%6=r%6 at rr6; dsimp [r,h] at *; omega
  have wm : w≡2 [ZMOD 3] := by
    change w%3=2; change rr%6=r%6 at rr6; change J%3=0 at j3; change d%3=1 at d3
    dsimp only [h,r] at ww rr6; omega
  have wh : B<w := by omega
  have vp : v≡a [ZMOD 2] := by change v%6=J%6 at v6; change v%2=(J+2*d)%2; omega
  have sq : a*v^2-h*rr^2=a*J^2-h*r^2 := by
    dsimp only [v,rr,Q]; linear_combination (a*J^2-h*r^2)*unit
  have cq := (first_iff u d J).1 first
  have eq : 3*a*v^2=4*residual u d-a^3+h^3+3*h*(2*w-h)^2 := by
    rw [ww]; dsimp only [a,h,r] at sq ⊢; unfold residual; linear_combination 3*sq-4*d*cq
  have eq' : 3*(J+2*d)*v^2=4*residual u d-(J+2*d)^3+(J+d)^3+3*(J+d)*(2*w-J-d)^2 := by
    dsimp only [a,h] at eq; linear_combination eq
  obtain ⟨x,y,sm,rep⟩ := (second_iff u d w J).2 ⟨v,vp,eq'⟩
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.1 j3
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.1 d3
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 wm
  have Ji : J= -3*i := by omega
  have dl : d=1-3*l := by omega
  have wk : w=2-3*k := by omega
  have form : core u d w=w^3+d*(6*J^2-5*d^2) := by unfold core; rw [cq]
  have nm : core u d w≡3 [ZMOD 9] := by
    rw [form,Ji,dl,wk]; apply Int.modEq_iff_dvd.2
    exact ⟨3*k^3-6*k^2+4*k+18*l*i^2-6*i^2-15*l^3+15*l^2-5*l,by ring⟩
  exact ⟨w,x,y,wh,wm,nm,sm,rep,(norm_identity u d w).symm⟩

/-- This example uses d=97 and coprime old numerator coordinates. -/
theorem numerical_witness : (250208835552782284707388560:ℤ)=core 1675 97 630135887 ∧
    (250208835552782284707388560:ℤ)=592312192^3+(-592311359)^3+630135151^3 ∧
    IsCoprime (1966:ℤ) (-1093) := by
  refine ⟨by decide,by decide,?_⟩
  exact ⟨-313,-563,by decide⟩


/-- Multiplication by 5+√24 on (2u−3d)+J√24 at fixed d. -/
def boost (d : ℤ) (z : ℤ×ℤ) : ℤ×ℤ := (5*z.1+12*z.2-6*d, 2*z.1+5*z.2-3*d)

theorem boost_invariant (d : ℤ) (z : ℤ×ℤ) (eq : firstSquare z.1 d z.2)
    (cop : IsCoprime z.1 d) :
    firstSquare (boost d z).1 d (boost d z).2 ∧ IsCoprime (boost d z).1 d := by
  obtain ⟨a,b,bez⟩ := cop.pow_left (m:=2)
  have I : (5*z.1+12*z.2-6*d)*(5*z.1-12*z.2)=z.1^2+d*(42*z.1+72*z.2-336*d) := by
    unfold firstSquare at eq; linear_combination 6*eq
  refine ⟨?_,⟨a*(5*z.1-12*z.2),b-a*(42*z.1+72*z.2-336*d),?_⟩⟩
  · unfold firstSquare boost at *; dsimp; linear_combination eq
  · dsimp only [boost]; linear_combination bez+a*I

def firstOrbit (d : ℤ) (z : ℤ×ℤ) : ℕ → ℤ×ℤ
  | 0 => z
  | k+1 => boost d (boost d (boost d (firstOrbit d z k)))

/-- Every primitive first-square seed in the positive cone gives unbounded
new primitive u at the same d. -/
theorem unbounded_u {u d J : ℤ} (dp : 0<d) (up : 3*d≤u) (jp : 3*d≤J)
    (j3 : J≡0 [ZMOD 3]) (un : ¬3∣u) (cop : IsCoprime u d) (eq : firstSquare u d J)
    (B : ℤ) : ∃ y K : ℤ, B<y ∧ 3*d≤K ∧ K≡0 [ZMOD 3] ∧ ¬3∣y ∧ IsCoprime y d ∧ firstSquare y d K := by
  let z : ℤ×ℤ := (u,J)
  have all (k : ℕ) : let v := firstOrbit d z k;
      (k:ℤ)+3*d≤v.1 ∧ 3*d≤v.2 ∧ v.2≡0 [ZMOD 3] ∧ ¬3∣v.1 ∧ IsCoprime v.1 d ∧ firstSquare v.1 d v.2 := by
    induction k with
    | zero => exact ⟨by simpa [firstOrbit,z] using up,jp,j3,un,cop,eq⟩
    | succ k ih =>
      obtain ⟨lo,hi,rr,unit,c,e⟩ := ih
      have h1 := boost_invariant d _ e c
      have h2 := boost_invariant d _ h1.1 h1.2
      have h3 := boost_invariant d _ h2.1 h2.2
      refine ⟨?_,?_,?_,?_,h3.2,h3.1⟩
      all_goals dsimp only [firstOrbit,boost] at *
      · push_cast; omega
      · omega
      · change (firstOrbit d z k).2%3=0 at rr; change _%3=0; omega
      · omega
  let k := (B+1).toNat
  obtain ⟨lo,hi,rr,unit,c,e⟩ := all k
  refine ⟨_,_,?_,hi,rr,unit,c,e⟩
  have : B<(k:ℤ) := by dsimp [k]; omega
  omega

/-- A single primitive parametrization of the first conic already gives
unbounded positive d and viable seeds in each such d-layer. -/
theorem unbounded_d (B : ℤ) : ∃ d u J : ℤ, B<d ∧ 0<d ∧ 3*d≤u ∧ 3*d≤J ∧
    d≡1 [ZMOD 3] ∧ J≡0 [ZMOD 3] ∧ ¬3∣u ∧ IsCoprime u d ∧ firstSquare u d J := by
  let b := |B|+1
  let m := 1+719*282*b
  let k := 282^2*b
  let d := paramD m k
  let u := paramU m k
  let t := paramT m k
  have cop : IsCoprime m k := ⟨1-719*282*b,719^2*b,by dsimp [m,k]; ring⟩
  have k282 : 282∣k := ⟨282*b,by dsimp [k]; ring⟩
  have dp : d=3166407108*b^2+405516*b+1 := by dsimp [d,paramD,m,k]; ring
  have up : u=0+(-5)*(1+719*282*b)^2+36*(1+719*282*b)*(282^2*b)-48*(282^2*b)^2 := by dsimp [u,paramU,m,k]; ring
  have bp : 1≤b := by dsimp [b]; have := abs_nonneg B; omega
  have bl : B<b := by dsimp [b]; have := le_abs_self B; omega
  have pp : 0<d := by rw [dp]; positivity
  have limit : B<d := by rw [dp]; nlinarith [sq_nonneg b]
  have uu : 3*d≤u := by dsimp [u,d,paramU,paramD,m,k]; nlinarith [sq_nonneg (b-1)]
  have tt : 0≤t := by dsimp [t,paramT,m,k]; nlinarith [sq_nonneg (b-1)]
  have md : d≡1 [ZMOD 3] := by change d%3=1; rw [dp]; omega
  have mt : t≡0 [ZMOD 3] := by change t%3=0; dsimp [t,paramT,m,k]; ring_nf; omega
  have mu : ¬3∣u := by rw [up]; ring_nf; omega
  refine ⟨d,u,t+3*d,limit,pp,uu,by omega,md,?_,mu,parameters_coprime _ _ cop k282,parameterized _ _⟩
  change t%3=0 at mt; change (t+3*d)%3=0; omega


/-- An integral cancellation with the prescribed nonlinear third coordinate,
including global primitivity of the input numerator pair. -/
def works (d u w : ℤ) := IsCoprime (u+3*d) (6*d-u) ∧ w≡2 [ZMOD 3] ∧ core u d w≡3 [ZMOD 9] ∧
  ∃ J x y : ℤ, 3*d≤J ∧ firstSquare u d J ∧ x+y=J+2*d ∧
    core u d w=x^3+y^3+(w-J-d)^3 ∧
    27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3

theorem independent_inputs (D₀ : ℤ) : ∃ d : ℤ, D₀<d ∧ ∀ U₀ : ℤ, ∃ u : ℤ, U₀<u ∧
    ∀ W₀ : ℤ, ∃ w : ℤ, W₀<w ∧ works d u w := by
  obtain ⟨d,u,J,dl,dp,up,jp,d3,j3,un,cop,eq⟩ := unbounded_d D₀
  refine ⟨d,dl,fun U₀ => ?_⟩
  obtain ⟨v,K,ub,kp,k3,v3,cv,f⟩ := unbounded_u dp up jp j3 un cop eq U₀
  refine ⟨v,ub,fun W₀ => ?_⟩
  obtain ⟨w,x,y,wb,w3,n3,sm,rep,old⟩ := unbounded_w dp kp d3 k3 f W₀
  exact ⟨w,wb,old_pair_coprime cv v3,w3,n3,K,x,y,kp,f,sm,rep,old⟩

open Polynomial

/-- Algebraic density on all three affine input coordinates, with primitive
numerator pairs. -/
theorem dense (F : ℚ[X][X][X]) (h : ∀ d u w : ℤ, works d u w →
    ((F.map (mapRingHom (evalRingHom (d:ℚ)))).map (evalRingHom (u:ℚ))).eval (w:ℚ)=0) : F=0 := by
  apply Polynomial.ext; intro i; simp only [coeff_zero]
  apply Polynomial.ext; intro j; simp only [coeff_zero]
  apply Effective.zero_of_unbounded_integral_roots
  intro D₀
  obtain ⟨d,dl,outer⟩ := independent_inputs D₀
  let G := F.map (mapRingHom (evalRingHom (d:ℚ)))
  have inner (u : ℤ) (zz : ∀ W₀ : ℤ, ∃ w : ℤ, W₀<w ∧ works d u w) : G.map (evalRingHom (u:ℚ))=0 := by
    apply Effective.zero_of_unbounded_integral_roots
    intro B
    obtain ⟨w,wb,good⟩ := zz B
    exact ⟨w,wb,h d u w good⟩
  have ci : G.coeff i=0 := by
    apply Effective.zero_of_unbounded_integral_roots
    intro U₀
    obtain ⟨u,ub,zz⟩ := outer U₀
    exact ⟨u,ub,by simpa using congrArg (fun p : ℚ[X] => p.coeff i) (inner u zz)⟩
  exact ⟨d,dl,by simpa [G] using congrArg (fun p : ℚ[X] => p.coeff j) ci⟩

end ThreeCubesResearch.RamifiedMixedPrimitive
