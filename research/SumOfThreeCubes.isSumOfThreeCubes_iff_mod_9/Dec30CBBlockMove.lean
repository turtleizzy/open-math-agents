import Dec30CBBlockFamily

/-! Changing the level by a represented multiplier preserves old congruences, primitivity and local cubes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Block

section Clean

variable {M : ℤ}

structure Clean (M : ℤ) (R : ℕ) : Prop where
  pos : 0<R
  sq : Squarefree R
  free : IsCoprime M (R:ℤ)
  unit : ¬3 ∣ R.totient

theorem clean (m : 3∣M) (S : Finset ℕ) (h : ↑S⊆Stream M) : Clean M (∏ p∈S,p) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp,by simp,by simp;exact ⟨0,1,by ring⟩,by simp⟩
  | @insert p S hp ih =>
    have a : p∈Stream M := h (by simp)
    have i : ↑S⊆Stream M := fun q hq => h (by simp [show q∈S from hq])
    have g : p.Coprime (∏ q∈S,q) := Nat.Coprime.prod_right fun q l =>
      (Nat.coprime_primes a.1 (i l).1).mpr (by intro e;exact hp (e.symm ▸ l))
    have v : 3∣(p:ℤ)+1 := m.trans a.2
    obtain ⟨k,l⟩ := a.2
    have f : IsCoprime M p := ⟨k,-1,by linear_combination -l⟩
    rw [Finset.prod_insert hp]
    refine ⟨mul_pos a.1.pos (ih i).pos,(Nat.squarefree_mul g).mpr
      ⟨a.1.squarefree,(ih i).sq⟩,?_,?_⟩
    · rw [Nat.cast_mul]
      exact f.mul_right (ih i).free
    rw [Nat.totient_mul g,Nat.totient_prime a.1,Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨by omega,(ih i).unit⟩

variable {R : ℕ} {f x : ℤ}

theorem Clean.lower (h : Clean M R) (i : f∣M) : Clean f R :=
  ⟨h.pos,h.sq,h.free.of_isCoprime_of_dvd_left i,h.unit⟩

theorem Clean.local (h : Clean M R) (m : 3∣M) (i : IsCoprime x (R:ℤ)) : Local (R:ℤ) x := by
  have g : ¬3 ∣ (R:ℤ).natAbs.totient := by simpa using h.unit
  obtain ⟨t,u,v⟩ := Six.every_unit g i
  exact away_cube u v (h.free.of_isCoprime_of_dvd_left m)

#print axioms clean
#print axioms Clean.local

end Clean

section Scalar

variable {D M x y h n : ℤ} {R : ℕ}

/-- The two scalar factors of a toric norm move are units at every new prime
whenever their squared shifts differ from the discriminant by a unit. -/
theorem scalar_unit (hR : Squarefree R) (i : IsCoprime (h^2-D) (R:ℤ))
    (v : x^2-D*y^2=R) : IsCoprime (x+h*y) (R:ℤ) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp e f
  have u : (p:ℤ)∣x+h*y := Int.natCast_dvd.mpr e
  have w : (p:ℤ)∣R := Int.natCast_dvd.mpr f
  have j : IsCoprime (p:ℤ) (h^2-D) := i.symm.of_isCoprime_of_dvd_left w
  have l : (p:ℤ)∣(h^2-D)*y^2 := by
    rw [show (h^2-D)*y^2=R-(x+h*y)*(x-h*y) by linear_combination v]
    exact dvd_sub w (dvd_mul_of_dvd_left u _)
  have b : (p:ℤ)∣y := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    (j.dvd_of_dvd_mul_left l)
  have a : (p:ℤ)∣x := by
    rw [show x=x+h*y-h*y by ring]
    exact dvd_sub u (dvd_mul_of_dvd_right b _)
  apply Nat.squarefree_iff_prime_squarefree.mp hR p hp
  have k : ((p:ℤ)*p)∣(R:ℤ) := by
    rw [←v,←sq]
    exact dvd_sub (pow_dvd_pow_of_dvd a 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd b 2) _)
  exact_mod_cast k

theorem fixed (l : 9∣M) (q : M∣x-1) : x≠0 ∧ Local M x :=
  ⟨by have := l.trans q;omega,deep l q⟩

#print axioms scalar_unit

end Scalar

section Seed

structure Seed where
  n : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  nz : n≠0
  pt : Mixed n a b c d

namespace Seed

variable (P : Seed)

def disc := P.c^2-4*P.a*P.b
def control := 36*P.n*P.a*P.b*P.c

theorem control_ne : P.control≠0 := by
  obtain ⟨a,b,c⟩ := P.pt.row.nz P.pt.dn
  have h := P.nz
  unfold control
  positivity

theorem proper : RealDisc P.disc := by
  have f : P.a*P.b*P.c=P.d^3 := P.pt.row.cube
  have a : P.a*P.b<0 := by
    by_contra! g
    have q : P.a*P.b*(P.c*P.d)≤0 := mul_nonpos_of_nonneg_of_nonpos g P.pt.sign.le
    rw [←mul_assoc,f,←pow_succ] at q
    exact (by have i := P.pt.dn;positivity : 0<P.d^4).not_ge q
  have i : 0<P.disc := by unfold disc;nlinarith [sq_nonneg P.c]
  refine ⟨i,?_⟩
  intro x y h
  by_cases z : y=0
  · subst y
    simp at h
    exact ⟨h,rfl⟩
  exfalso
  have c : (P.c:ℚ)≠0 := by exact_mod_cast (P.pt.row.nz P.pt.dn).2.2
  have d : (P.d:ℚ)≠0 := by exact_mod_cast P.pt.dn
  have u : (y:ℚ)≠0 := by exact_mod_cast z
  have e : (P.a:ℚ)*P.b*P.c=(P.d:ℚ)^3 := by exact_mod_cast f
  have v : (x:ℚ)^2=((P.c:ℚ)^2-4*P.a*P.b)*(y:ℚ)^2 := by
    unfold disc at h
    exact_mod_cast h
  apply nonsquare_rat (y:=(x:ℚ)/(y*P.c)) (div_ne_zero d c)
  field_simp
  linear_combination P.c*v-4*(y:ℚ)^2*e

/-- A move preserves the old slope and prescribed congruences. In addition,
all three entries are units at every prime of the new multiplier. -/
structure Shift (K : ℤ) (R : ℕ) (Q : Seed) : Prop where
  level : Q.n=P.n*R
  slope : P.c*Q.d=P.d*Q.c
  a : K∣Q.a-P.a
  b : K∣Q.b-P.b
  c : K∣Q.c-P.c
  d : K∣Q.d-P.d
  au : IsCoprime Q.a (R:ℤ)
  bu : IsCoprime Q.b (R:ℤ)
  cu : IsCoprime Q.c (R:ℤ)

#print axioms proper

end Seed

end Seed

section Move

namespace Seed

variable (P : Seed) {M K : ℤ} {R : ℕ}

theorem prim {A B C : ℤ} (l : A+B+C=P.n*R)
    (a : P.n∣A-P.a) (b : P.n∣B-P.b) (c : P.n∣C-P.c) (v : IsCoprime A R) :
    Primitive A B C := by
  obtain ⟨i,j,k,h⟩ := P.pt.pr
  obtain ⟨x,p⟩ := a
  obtain ⟨y,q⟩ := b
  obtain ⟨z,t⟩ := c
  obtain ⟨u,w,e⟩ := v
  let f := i*x+j*y+k*z
  refine ⟨i-f*(P.n*u+w),j-f*w,k-f*w,?_⟩
  unfold f
  linear_combination h+i*p+j*q+k*t-(i*x+j*y+k*z)*(P.n*e+w*l)

theorem move (i : P.control∣M) (m : K∣M) (h : Clean M R)
    (r : Return P.disc M R) : ∃ Q : Seed, P.Shift K R Q := by
  obtain ⟨x,y,e,⟨z,v⟩,w,l⟩ := r
  have p := P.pt.row.level
  let F := x+(-(P.c+2*P.b))*y
  let G := x+(P.c+2*P.a)*y
  have mf : M∣F-1 :=
    ⟨z-(P.c+2*P.b)*w,by unfold F;linear_combination v-(P.c+2*P.b)*l⟩
  have mg : M∣G-1 :=
    ⟨z+(P.c+2*P.a)*w,by unfold G;linear_combination v+(P.c+2*P.a)*l⟩
  have mn : P.n∣M := dvd_trans ⟨36*P.a*P.b*P.c,by unfold control;ring⟩ i
  have m9 : 9∣M := dvd_trans ⟨4*P.n*P.a*P.b*P.c,by unfold control;ring⟩ i
  have dn := mul_ne_zero (mul_ne_zero P.pt.dn (fixed m9 mf).1) (fixed m9 mg).1
  have af : IsCoprime F (R:ℤ) := by
    apply scalar_unit h.sq _ e
    apply h.free.of_isCoprime_of_dvd_left
    apply dvd_trans _ i
    have u : (-(P.c+2*P.b))^2-P.disc=4*P.b*P.n := by
      unfold disc;linear_combination 4*P.b*p
    rw [u]
    exact ⟨9*P.a*P.c,by unfold control;ring⟩
  have ag : IsCoprime G (R:ℤ) := by
    apply scalar_unit h.sq _ e
    apply h.free.of_isCoprime_of_dvd_left
    apply dvd_trans _ i
    have u : (P.c+2*P.a)^2-P.disc=4*P.a*P.n := by
      unfold disc;linear_combination 4*P.a*p
    rw [u]
    exact ⟨9*P.b*P.c,by unfold control;ring⟩
  have a : IsCoprime (P.a*F^2) (R:ℤ) :=
    (h.free.of_isCoprime_of_dvd_left
      (dvd_trans ⟨36*P.n*P.b*P.c,by unfold control;ring⟩ i)).mul_left af.pow_left
  have b : IsCoprime (P.b*G^2) (R:ℤ) :=
    (h.free.of_isCoprime_of_dvd_left
      (dvd_trans ⟨36*P.n*P.a*P.c,by unfold control;ring⟩ i)).mul_left ag.pow_left
  have c : IsCoprime (P.c*F*G) (R:ℤ) :=
    ((h.free.of_isCoprime_of_dvd_left
      (dvd_trans ⟨36*P.n*P.a*P.b,by unfold control;ring⟩ i)).mul_left af).mul_left ag
  have row : Row (P.n*R) (P.a*F^2) (P.b*G^2) (P.c*F*G) (P.d*F*G) := by
    constructor
    · unfold F G
      unfold disc at e
      linear_combination (x^2-(P.c^2-4*P.a*P.b)*y^2)*p+P.n*e
    linear_combination F^3*G^3*P.pt.row.cube
  have u (r : ℤ) : M∣r*F*G-r := by
    rw [show r*F*G-r=(F-1)*(r*G)+(G-1)*r by ring]
    exact dvd_add (dvd_mul_of_dvd_left mf _) (dvd_mul_of_dvd_left mg _)
  have f : M∣P.a*F^2-P.a := by
    rw [show P.a*F^2-P.a=(F-1)*(F+1)*P.a by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left mf _) _
  have g : M∣P.b*G^2-P.b := by
    rw [show P.b*G^2-P.b=(G-1)*(G+1)*P.b by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left mg _) _
  have pr := P.prim row.level (mn.trans f) (mn.trans g) (mn.trans (u P.c)) a
  have sg : P.c*F*G*(P.d*F*G)<0 := by
    rw [show P.c*F*G*(P.d*F*G)=P.c*P.d*(F*G)^2 by ring]
    exact mul_neg_of_neg_of_pos P.pt.sign
      (sq_pos_of_ne_zero (mul_ne_zero (fixed m9 mf).1 (fixed m9 mg).1))
  have nr : (R:ℤ)≠0 := by exact_mod_cast h.pos.ne'
  refine ⟨⟨P.n*R,_,_,_,_,mul_ne_zero P.nz nr,⟨row,pr,dn,sg⟩⟩,
    rfl,?_,m.trans f,m.trans g,m.trans (u _),m.trans (u _),a,b,c⟩
  change P.c*(P.d*F*G)=P.d*(P.c*F*G)
  ring

#print axioms prim
#print axioms move

end Seed

end Move

section Local

variable {n m x y s : ℤ}

theorem old (v : 9*n*x∣y-x) (h : s*x≠0 ∧ Local (3*n) (s*x)) :
    s*y≠0 ∧ Local (3*n) (s*y) := by
  obtain ⟨z,t⟩ := v
  have g : 9*n∣(1+9*n*z)-1 := ⟨z,by ring⟩
  obtain ⟨i,a⟩ := fixed (dvd_mul_right _ _) g
  rw [show s*y=s*x*(1+9*n*z) by linear_combination s*t]
  exact ⟨mul_ne_zero h.1 i,h.2.mul (a.lower ⟨3,by ring⟩)⟩

namespace Seed

def Fits (P : Seed) (s : ℤ) := Scaled (3*P.n) s P.a P.b P.c P.d

variable {P Q : Seed} {K : ℤ} {R : ℕ}

theorem Shift.lower (h : P.Shift m R Q) (v : K∣m) : P.Shift K R Q :=
  ⟨h.level,h.slope,v.trans h.a,v.trans h.b,v.trans h.c,v.trans h.d,h.au,h.bu,h.cu⟩

theorem Shift.fits (h : P.Shift m R Q) (i : P.control∣m) (c : Clean m R)
    (u : IsCoprime s (R:ℤ)) (f : P.Fits s) : Q.Fits s := by
  have a : 9*P.n*P.a∣m := dvd_trans ⟨4*P.b*P.c,by unfold control;ring⟩ i
  have b : 9*P.n*P.b∣m := dvd_trans ⟨4*P.a*P.c,by unfold control;ring⟩ i
  have z : 9*P.n*P.c∣m := dvd_trans ⟨4*P.a*P.b,by unfold control;ring⟩ i
  have t : 3*P.n∣m := dvd_trans ⟨3*P.a,by ring⟩ a
  have e : 3∣m := dvd_trans (dvd_mul_right _ _) t
  have d : IsCoprime (3*P.n) (R:ℤ) := c.free.of_isCoprime_of_dvd_left t
  obtain ⟨j,k,l⟩ := f
  obtain ⟨v,x⟩ := old (a.trans h.a) j
  obtain ⟨w,y⟩ := old (b.trans h.b) k
  obtain ⟨r,p⟩ := old (z.trans h.c) l
  unfold Fits
  rw [h.level,← mul_assoc]
  exact ⟨⟨v,x.crt (c.local e (u.mul_left h.au)) d⟩,
    ⟨w,y.crt (c.local e (u.mul_left h.bu)) d⟩,
    r,p.crt (c.local e (u.mul_left h.cu)) d⟩

theorem Fits.grid (i : P.Fits s) : LocalGrid P.n s := local_grid_of P.nz P.pt i

theorem Fits.full (i : P.Fits 1) :
    Grid P.n (Full (3*P.n)) ∧ ∀ bad : Finset ℚ,
      Grid P.n (fun a b c d => Full (3*P.n) a b c d ∧ Free bad a c) := by
  rw [←scale_one]
  exact i.grid

#print axioms Shift.fits
#print axioms Fits.full

end Seed

end Local

end Block

end ThreeCubesResearch.Bridge
