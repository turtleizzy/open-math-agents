import RamifiedMixedTargetClass

/-! One primitive numerator pair, its Pell orbit of representations, and
its local data at 3 and 7 for simultaneous approximation to 114. -/
namespace ThreeCubesResearch.RamifiedMixedApproximation
open RamifiedCancellation RamifiedMixedPrimitive RamifiedMixedSeven

abbrev u : ℤ := 16241912
abbrev d : ℤ := 3223685
abbrev J : ℤ := 6483483
abbrev a : ℤ := J-d
abbrev h : ℤ := J-2*d
abbrev N : ℤ := a*h
abbrev P : ℤ := 112912302464868354504355115398318562833912186085
abbrev Q : ℤ := 329089582757717065374549333391887205202274
abbrev D : ℤ := RamifiedMixedPrimitive.residual u d
abbrev target : ℤ := 114-D

/-- Coordinates in the quadratic algebra with square root of N. -/
def unit {R : Type*} [CommRing R] (M p q : R) : ℕ → R×R
  | 0 => (1,0)
  | k+1 => let (A,B) := unit M p q k; (p*A+M*q*B,q*A+p*B)

theorem seed : firstSquare u d J ∧ P^2-N*Q^2=1 ∧
    IsCoprime (u+3*d) (6*d-u) ∧ target= -645551257607886359051 ∧
    target%343=0 ∧ (target/343)%7=1 ∧ (J-d)^3%81=target%81 ∧ 49∣h := by
  refine ⟨by unfold firstSquare; decide,by decide,old_pair_coprime ?_ (by decide),by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨-1420372,7156269,by decide⟩

/-- Modular data for the matrix step of exponent 24, including its
exact three-adic order in the off-diagonal coefficient. -/
theorem step24 :
    (unit (N:ZMod 27) P Q 24).2≠0 ∧ (unit (N:ZMod 9) P Q 24).2=0 ∧
    (unit (N:ZMod 7) P Q 24).2≠0 ∧ (unit (N:ZMod 49) P Q 24).1=1 ∧
    (J+3*d)%9=6 ∧ ¬7∣a*(J+3*d) := by decide +kernel

/-- The integral output orbit, in the coordinates v=x−y and r=2w−h. -/
def orbit : ℕ → ℤ×ℤ
  | 0 => (J+3*d,J)
  | k+1 => let (v,r) := orbit k; (P*v+h*Q*r,a*Q*v+P*r)

theorem orbit_invariants (k : ℕ) : let (v,r) := orbit k;
    v%2=a%2 ∧ r%2=h%2 ∧ v%3=0 ∧ r%3=0 ∧
    (k:ℤ)+J≤r ∧ 0<v ∧ a*v^2-h*r^2=a*(J+3*d)^2-h*J^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨vp,rp,v3,r3,rl,vl,form⟩ := ih
    dsimp only [orbit]; push_cast
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    case refine_7 => linear_combination (a*(orbit k).1^2-h*(orbit k).2^2)*seed.2.1+form
    all_goals norm_num [P,Q,a,h,J,d] at vp rp rl ⊢; omega

theorem output (k : ℕ) : let r := (orbit k).2; let w := (r+h)/2;
    (k:ℤ)≤2*w ∧ w≡1 [ZMOD 3] ∧ ∃ x y : ℤ,
    x+y=a ∧ core u d w=x^3+y^3+(w-h)^3 ∧
    27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3 := by
  let v := (orbit k).1
  let r := (orbit k).2
  let w := (r+h)/2
  obtain ⟨v2,r2,v3,r3,rl,vl,form⟩ := orbit_invariants k
  change r%2=h%2 at r2
  change r%3=0 at r3
  have wr : 2*w-h=r := by dsimp [w]; omega
  change (k:ℤ)+J≤r at rl
  change a*v^2-h*r^2=a*(J+3*d)^2-h*J^2 at form
  have e := (first_iff u d J).1 seed.1
  have cond : 3*(J-d)*v^2=4*RamifiedMixedPrimitive.residual u d-(J-d)^3+(J-2*d)^3+
      3*(J-2*d)*(2*w-J+2*d)^2 := by
    rw [show 2*w-J+2*d=r by dsimp only [h] at wr; omega]
    unfold RamifiedMixedPrimitive.residual; linear_combination 3*form-4*d*e
  obtain ⟨x,y,sm,out⟩ := (secondary_iff u d w J).2 ⟨v,v2,cond⟩
  change (k:ℤ)≤2*w ∧ w≡1 [ZMOD 3] ∧ _
  exact ⟨by norm_num [J,h,d] at wr rl; omega,(show w%3=1 by norm_num [J,h,d] at wr; omega),x,y,sm,by convert out using 1; ring,(norm_identity u d w).symm⟩


/-- Binary powering in the quadratic algebra, equally in integers and
in the residue ring. Bits are listed from least to most significant. -/
def mulUnit {R : Type*} [CommRing R] (M : R) (u v : R×R) : R×R :=
  (u.1*v.1+M*u.2*v.2, u.1*v.2+u.2*v.1)

def bits {R : Type*} [CommRing R] (M : R) (base : R×R) : List Bool → R×R
  | [] => (1,0)
  | b::bs => let z := bits M base bs; let w := mulUnit M z z
             if b then mulUnit M w base else w

theorem bits_norm (bs : List Bool) : let z := bits N (P,Q) bs; z.1^2-N*z.2^2=1 := by
  have mult (x y : ℤ×ℤ) (hx : x.1^2-N*x.2^2=1) (hy : y.1^2-N*y.2^2=1) :
      (mulUnit N x y).1^2-N*(mulUnit N x y).2^2=1 := by
    dsimp [mulUnit]; linear_combination (y.1^2-N*y.2^2)*hx+hy
  induction bs with
  | nil => simp [bits]
  | cons b bs ih =>
    cases b
    · exact mult _ _ ih ih
    · exact mult _ _ (mult _ _ ih ih) seed.2.1

theorem bits_cast (m : ℕ) (bs : List Bool) :
    let z := bits N (P,Q) bs
    ((z.1:ZMod m),(z.2:ZMod m))=bits (N:ZMod m) (P,Q) bs := by
  have mult (x y : ℤ×ℤ) :
      (((mulUnit N x y).1:ZMod m),((mulUnit N x y).2:ZMod m))=
        mulUnit (N:ZMod m) (x.1,x.2) (y.1,y.2) := by simp [mulUnit]
  induction bs with
  | nil => simp [bits]
  | cons b bs ih =>
    cases b <;> simp only [bits,Bool.false_eq_true,if_false,if_true]
    · rw [mult,ih]
    · rw [mult,mult,ih]

/-- Every positive norm-one witness with the indicated parity yields
an actual integral input/output pair. -/
theorem unit_output {p q : ℤ} (eq : p^2-N*q^2=1) (p2 : p%2=1) (q2 : q%2=0) :
    let r := a*q*(J+3*d)+p*J; let w := (r+h)/2
    ∃ x y : ℤ, x+y=a ∧ core u d w=x^3+y^3+(w-h)^3 ∧
      27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3 := by
  let v := p*(J+3*d)+h*q*J
  let r := a*q*(J+3*d)+p*J
  let w := (r+h)/2
  have wr : 2*w-h=r := by dsimp [w,r,h,a,J,d]; omega
  have v2 : v%2=a%2 := by dsimp [v,a,h,J,d]; omega
  have inv : a*v^2-h*r^2=a*(J+3*d)^2-h*J^2 := by
    dsimp only [v,r]; linear_combination (a*(J+3*d)^2-h*J^2)*eq
  have e := (first_iff u d J).1 seed.1
  have cond : 3*(J-d)*v^2=4*RamifiedMixedPrimitive.residual u d-(J-d)^3+(J-2*d)^3+
      3*(J-2*d)*(2*w-J+2*d)^2 := by
    rw [show 2*w-J+2*d=r by dsimp only [h] at wr; omega]
    unfold RamifiedMixedPrimitive.residual; linear_combination 3*inv-4*d*e
  obtain ⟨x,y,sm,out⟩ := (secondary_iff u d w J).2 ⟨v,v2,cond⟩
  exact ⟨x,y,sm,by convert out using 1; ring,(norm_identity u d w).symm⟩

abbrev precision : ℕ := 2046526777500669368329342638102622164679041

private def certificate : List Bool := [false,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true]

private theorem from_residue (bs : List Bool) (model : bits (N:ZMod (2*precision)) (P,Q) bs=(2402100398632710288638302593408083141340823,194404119515929072796337882219501806006484)) : ∃ w x y : ℤ, core u d w≡114 [ZMOD precision] ∧
    x+y=a ∧ core u d w=x^3+y^3+(w-h)^3 ∧
    27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3 := by
  let p := (bits N (P,Q) bs).1
  let q := (bits N (P,Q) bs).2
  have cast := bits_cast (2*precision) bs
  have cast := cast.trans model
  have pc : (p:ZMod (2*precision))=2402100398632710288638302593408083141340823 := congrArg (fun x : ZMod (2*precision) × ZMod (2*precision) => x.1) cast
  have qc : (q:ZMod (2*precision))=194404119515929072796337882219501806006484 := congrArg (fun x : ZMod (2*precision) × ZMod (2*precision) => x.2) cast
  have hp := (ZMod.intCast_eq_intCast_iff p 2402100398632710288638302593408083141340823 (2*precision)).1 pc
  have hq := (ZMod.intCast_eq_intCast_iff q 194404119515929072796337882219501806006484 (2*precision)).1 qc
  change p%4093053555001338736658685276205244329358082=2402100398632710288638302593408083141340823 at hp
  change q%4093053555001338736658685276205244329358082=194404119515929072796337882219501806006484 at hq
  let w := (a*q*(J+3*d)+p*J+h)/2
  obtain ⟨x,y,sm,out,old⟩ := unit_output (bits_norm bs) (by change p%2=1; omega) (by change q%2=0; omega)
  have wm : w≡2035922149305118682580088904396699232234169 [ZMOD precision] := by
    dsimp [w,a,h,J,d,precision]; change _%2046526777500669368329342638102622164679041=2035922149305118682580088904396699232234169; omega
  have wc := (wm.pow 3).add_right D
  refine ⟨w,x,y,wc.trans ?_,sm,out,old⟩
  decide

/-- An unconditional integral old/new pair with the exact target residue
to 32 places simultaneously at three and seven. -/
theorem approximation32 : ∃ w x y : ℤ, core u d w≡114 [ZMOD precision] ∧
    x+y=a ∧ core u d w=x^3+y^3+(w-h)^3 ∧
    27*core u d w=(u+3*d)^3+(6*d-u)^3+(3*w)^3 := from_residue certificate (by decide +kernel)

/-- Every target in this fixed orbit is odd, which separates simultaneous
approximation at 3 and 7 from an integral witness for 114. -/
theorem odd_targets (k : ℕ) : let w := ((orbit k).2+h)/2; core u d w % 2=1 := by
  have four (i : ℕ) : (orbit i).2 % 4=3 := by
    induction i with
    | zero => decide
    | succ i ih => dsimp only [orbit]; norm_num [a,J,d,P,Q]; omega
  let w := ((orbit k).2+h)/2
  have even : w%2=0 := by have hh := four k; dsimp [w,h,J,d]; omega
  change core u d w % 2=1
  have cube := (show w≡0 [ZMOD 2] from even).pow 3
  change w^3%2=0 at cube
  unfold core
  rw [Int.add_emod,cube]
  decide

end ThreeCubesResearch.RamifiedMixedApproximation
