import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
/-! No marked radial plane of the level 114 contains both an integer point and
an affine point of exact denominator two. The kernel checks the prime
factorizations for the sixteen remaining pairs and residue tests for the third
coordinate. The exported theorem uses the two original homogeneous triples. -/
namespace ThreeCubesResearch.RadialHalfPlane114
-- Each triple is positive and encoded in the order (j,l,r).
def triples : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => [(1,1,1)]
  | p::ps =>
    (triples ps).flatMap fun (j,l,r) =>
      (if p = 2 ∨ p = 3 then [] else [(p*j,l,r)]) ++ [(j,p*l,r),(j,l,p*r)]
theorem triples_complete {ps : List ℕ} (prime : ∀ p∈ps, Nat.Prime p)
    {j l r : ℕ} (cop : Nat.Coprime j 6) (prod : j*l*r=ps.prod) :
    (j,l,r)∈triples ps := by
  induction ps generalizing j l r with
  | nil =>
    simp only [List.prod_nil, mul_eq_one] at prod
    rcases prod with ⟨⟨rfl,rfl⟩,rfl⟩
    simp [triples]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have rem : ∀ k∈ps, Nat.Prime k := fun k h => prime k (by simp [h])
    rw [List.prod_cons] at prod
    have dv : p ∣ j*l*r := prod ▸ dvd_mul_right p ps.prod
    rcases hp.dvd_mul.mp dv with h | h
    · rcases hp.dvd_mul.mp h with hj | hl
      · obtain ⟨z, hz⟩ := hj
        have np : ¬(p=2 ∨ p=3) := by
          rintro (rfl|rfl)
          · have bad : Nat.Coprime 2 6 := cop.coprime_dvd_left ⟨z,hz⟩; exact (by decide : ¬Nat.Coprime 2 6) bad
          · have bad : Nat.Coprime 3 6 := cop.coprime_dvd_left ⟨z,hz⟩; exact (by decide : ¬Nat.Coprime 3 6) bad
        have zcop : Nat.Coprime z 6 := cop.coprime_dvd_left (hz ▸ dvd_mul_left z p)
        have eq : z*l*r=ps.prod := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          simpa only [hz,Nat.mul_assoc] using prod
        apply List.mem_flatMap.mpr ⟨(z,l,r),ih rem zcop eq,?_⟩
        simp [np,hz]
      · obtain ⟨z,hz⟩ := hl
        have eq : j*z*r=ps.prod := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc
            p*(j*z*r) = j*l*r := by rw [hz]; ring
            _ = _ := prod
        apply List.mem_flatMap.mpr ⟨(j,z,r),ih rem cop eq,?_⟩
        simp [hz]
    · obtain ⟨z,hz⟩ := h
      have eq : j*l*z=ps.prod := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc
          p*(j*l*z) = j*l*r := by rw [hz]; ring
          _ = _ := prod
      apply List.mem_flatMap.mpr ⟨(j,l,z),ih rem cop eq,?_⟩
      simp [hz]


def signs (x : ℕ) : List ℤ := [x,-(x:ℤ)]
theorem signs_mem (x : ℤ) : x∈signs x.natAbs := by cases x <;> simp [signs]; omega
def cubeAt (m : ℕ) (z : ℤ) : Bool :=
  (List.range m).any fun t => ((t:ℤ)^3 % (m:ℤ)) == z%(m:ℤ)
theorem actual_cube (m : ℕ) (pos : 0<m) (i : ℤ) : cubeAt m (i^3) = true := by
  apply List.any_eq_true.mpr
  let t := (i%(m:ℤ)).toNat
  have t0 : (t:ℤ) = i%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have t1 : t<m := by have := Int.emod_lt_of_pos i (show 0<(m:ℤ) by omega); omega
  refine ⟨t,List.mem_range.mpr t1,?_⟩
  apply beq_iff_eq.mpr
  rw [t0]
  exact (Int.mod_modEq i m).pow 3

def test (g h k j l r : ℤ) : Bool :=
  (j*l*r == k) && ((l+r)%(2*h)==0) && ((r-l)%(2*g)==0) &&
  (let v := (r-l)/(2*g)
   let F := 456-(j*h)^3-3*j*h*v^2
   let d := 4*h^3
   (F%d==0) && ([7,9,13,19].all fun m => cubeAt m (F/d)))

theorem test_of_data {g h j l r w v i k : ℤ} (hg:g≠0) (hh:h≠0)
    (prod:j*l*r=k) (ls:l=h*w-g*v) (rs:r=h*w+g*v)
    (cube:456=(j*h)^3+4*h^3*i^3+3*j*h*v^2) :
    test g h k j l r = true := by
  have sum : l+r=(2*h)*w := by rw [ls,rs]; ring
  have dif : r-l=(2*g)*v := by rw [ls,rs]; ring
  have eq : 456-(j*h)^3-3*j*h*v^2 = (4*h^3)*i^3 := by linear_combination cube
  have g0 : 2*g≠0 := mul_ne_zero (by decide) hg
  have h0 : 4*h^3≠0 := mul_ne_zero (by decide) (pow_ne_zero _ hh)
  simp [test,prod,sum,dif,eq,Int.mul_ediv_cancel_left _ g0,Int.mul_ediv_cancel_left _ h0,
    actual_cube 7 (by decide),actual_cube 9 (by decide),actual_cube 13 (by decide),actual_cube 19 (by decide)]

def check (g h : ℤ) (ps : List ℕ) : Bool :=
  let k := 456*((2*h)^3-g^3)/(3*g*h)
  (triples ps).all fun (j,l,r) =>
    (signs j).all fun J => (signs l).all fun L => (signs r).all fun R =>
      !(test g h k J L R)

def row (g h : ℤ) (ps : List ℕ) : Prop :=
  (∀p∈ps, Nat.Prime p) ∧
  (456*((2*h)^3-g^3)/(3*g*h)).natAbs=ps.prod ∧ check g h ps=true

theorem ruled {g h : ℤ} {ps : List ℕ} (done : row g h ps)
    {j l r w v i : ℤ} (hg:g≠0) (hh:h≠0) (cop:j.natAbs.Coprime 6)
    (prod:3*g*h*(j*l*r)=456*((2*h)^3-g^3))
    (ls:l=h*w-g*v) (rs:r=h*w+g*v)
    (cube:456=(j*h)^3+4*h^3*i^3+3*j*h*v^2) : False := by
  let k := 456*((2*h)^3-g^3)/(3*g*h)
  have den : 3*g*h≠0 := mul_ne_zero (mul_ne_zero (by decide) hg) hh
  have kr : j*l*r=k := by dsimp [k]; rw [←prod,Int.mul_ediv_cancel_left _ den]
  obtain ⟨pp,ka,cg⟩ := done
  have aa : j.natAbs*l.natAbs*r.natAbs=ps.prod := by rwa [←Int.natAbs_mul,←Int.natAbs_mul,kr]
  have mt := triples_complete pp cop aa
  have fail := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp cg _ mt) _ (signs_mem j)) _ (signs_mem l)) _ (signs_mem r)
  have bad : test g h k j l r = false := by simpa [k] using fail
  rw [test_of_data hg hh kr ls rs cube] at bad; contradiction

set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem row_1_0 : row 1 (-1) [19, 3, 3, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_1_1 : row 1 (2) [19, 7, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_1_2 : row 1 (-19) [67, 13, 7, 3, 3, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_1_3 : row 1 (38) [1951, 5, 5, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_16_0 : row 16 (-1) [19, 19, 3, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_16_1 : row 16 (2) [19, 7, 3, 3, 2, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_16_2 : row 16 (-19) [13, 7, 3, 3, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_16_3 : row 16 (38) [151, 5, 3, 3, 2, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_19_0 : row 19 (-1) [109, 7, 3, 3, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_19_1 : row 19 (2) [151, 5, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_19_2 : row 19 (-19) [19, 19, 3, 3, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_19_3 : row 19 (38) [19, 19, 7, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_304_0 : row 304 (-1) [1093, 17, 7, 3, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_304_1 : row 304 (2) [1951, 5, 5, 3, 3, 2, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_304_2 : row 304 (-19) [19, 19, 19, 3, 3, 3, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
private theorem row_304_3 : row 304 (38) [19, 19, 7, 3, 3, 2, 2, 2, 2] := by
  refine ⟨?_,by decide,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro p h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private def modFin (m : ℕ) (hm : 0<m) (x : ℤ) : Fin m :=
  ⟨(x%(m:ℤ)).toNat,by have := Int.emod_lt_of_pos x (show 0<(m:ℤ) by omega); omega⟩
private theorem modFin_int (m : ℕ) (hm : 0<m) (x : ℤ) :
    (((modFin m hm x).val:ℕ):ℤ)=x%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem triple_mod {a b c : ℤ} (eq:(a^3+b^3+c^3)%9=3) :
    a%3=1 ∧ b%3=1 ∧ c%3=1 := by
  have test : ∀ x y z : Fin 9,
      (((x.val:ℤ)^3+(y.val:ℤ)^3+(z.val:ℤ)^3)%9=3) →
      (x.val:ℤ)%3=1 ∧ (y.val:ℤ)%3=1 ∧ (z.val:ℤ)%3=1 := by decide +kernel
  have congr := (((Int.mod_modEq a 9).pow 3).add ((Int.mod_modEq b 9).pow 3)).add ((Int.mod_modEq c 9).pow 3)
  have h := test (modFin 9 (by decide) a) (modFin 9 (by decide) b) (modFin 9 (by decide) c)
  simp only [modFin_int] at h
  obtain ⟨ha,hb,hc⟩ := h (Eq.trans congr eq)
  omega

private theorem odd_j {h j i k : ℤ} (cop : IsCoprime i j)
    (level : 114 = h*(j*k+h^2*i^3)) : j%2=1 := by
  by_contra bad
  obtain ⟨u,ju⟩ : (2:ℤ)∣j := by omega
  by_cases he : (2:ℤ)∣ h
  · obtain ⟨v,hv⟩ := he
    rw [ju,hv] at level
    ring_nf at level
    omega
  · have ih : ¬(2:ℤ)∣i := by
      intro dv
      obtain ⟨u,v,eq⟩ := cop
      obtain ⟨w,iw⟩ := dv
      rw [iw,ju] at eq; ring_nf at eq; omega
    obtain ⟨v,hv⟩ : ∃ v : ℤ, h=2*v+1 := ⟨h/2,by omega⟩
    obtain ⟨w,iw⟩ : ∃ w : ℤ, i=2*w+1 := ⟨i/2,by omega⟩
    rw [ju,hv,iw] at level; ring_nf at level; omega

private theorem odd_factor {a b c g j i : ℤ} (prim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (sum : a+b=g*j) (zz:c=g*i) (gj:j%2=1) (ge:2∣g) :
    (j*(a^2-a*b+b^2)+g^2*i^3)%2=1 := by
  obtain ⟨d,gd⟩ := ge
  have c0 : (2:ℤ)∣c := ⟨d*i,by rw [zz,gd]; ring⟩
  have ab0 : (2:ℤ)∣a+b := ⟨d*j,by rw [sum,gd]; ring⟩
  obtain ⟨e,ae⟩ : ∃ e:ℤ, a=2*e+1 := ⟨a/2,by omega⟩
  obtain ⟨f,bf⟩ : ∃ f:ℤ, b=2*f+1 := ⟨b/2,by omega⟩
  obtain ⟨q,jq⟩ : ∃ q:ℤ, j=2*q+1 := ⟨j/2,by omega⟩
  rw [gd,ae,bf,jq]; ring_nf; omega

theorem small_parameters {A B C x y z g h j i : ℤ} (old:A^3+B^3+C^3=912)
    (new:x^3+y^3+z^3=114) (pg:0<g) (cop:IsCoprime i j)
    (prim:¬(2∣A ∧ 2∣B ∧ 2∣C)) (sa:A+B=g*j) (ca:C=g*i)
    (sx:x+y=h*j) (cz:z=h*i) :
    (g=1 ∨ g=16 ∨ g=19 ∨ g=304) ∧ (h= -1 ∨ h=2 ∨ h= -19 ∨ h=38) ∧
      j.natAbs.Coprime 6 := by
  have cube1 : 912=g*(j*(A^2-A*B+B^2)+g^2*i^3) := by
    linear_combination -old + (A^2-A*B+B^2)*sa + (C^2+C*(g*i)+(g*i)^2)*ca
  have cube2 : 114=h*(j*(x^2-x*y+y^2)+h^2*i^3) := by
    linear_combination -new + (x^2-x*y+y^2)*sx + (z^2+z*(h*i)+(h*i)^2)*cz
  have jo := odd_j cop cube2
  have oa := triple_mod (a:=A) (b:=B) (c:=C) (by rw [old]; decide)
  have neg : (-x)^3+(-y)^3+(-z)^3 = -114 := by linear_combination -new
  have ob := triple_mod (a:= -x) (b:= -y) (c:= -z) (by rw [neg]; decide)
  have s3 : (g*j)%3=2 := by rw [←sa]; omega
  have q3 : (h*j)%3=1 := by rw [←sx]; omega
  have gg3 : g%3≠0 := by intro t; rw [Int.mul_emod,t] at s3; norm_num at s3
  have jj3 : j%3≠0 := by intro t; rw [Int.mul_emod,t] at s3; norm_num at s3
  have gdiv : g∣912 := ⟨_,cube1⟩
  have hdiv : h∣114 := ⟨_,cube2⟩
  have ub := Int.le_of_dvd (by decide : 0<(912:ℤ)) gdiv
  have gs : g%2=1 ∨ (912/g)%2=1 := by
    by_cases d : (2:ℤ)∣g
    · right
      rw [cube1,Int.mul_ediv_cancel_left _ pg.ne']
      exact odd_factor prim sa ca jo d
    · left; omega
  have gtab : ∀ t : Fin 913, let G:ℤ := t.val
      0<G → G∣912 → G%3≠0 → (G%2=1 ∨ (912/G)%2=1) →
      G=1 ∨ G=16 ∨ G=19 ∨ G=304 := by decide +kernel
  let gt : Fin 913 := ⟨g.toNat,by omega⟩
  have eqg : ((gt.val:ℕ):ℤ)=g := by dsimp [gt]; omega
  have gg := gtab gt
  dsimp only at gg
  rw [eqg] at gg
  have G := gg pg gdiv gg3 gs
  have g3 : g%3=1 := by rcases G with t|t|t|t <;> rw [t] <;> decide
  rw [Int.mul_emod,g3] at s3
  have j3 : j%3=2 := by omega
  rw [Int.mul_emod,j3] at q3
  have h3 : h%3=2 := by omega
  have hp := Int.le_of_dvd (by decide : 0<(114:ℤ)) hdiv
  have hn := Int.le_of_dvd (by decide : 0<(114:ℤ)) ((neg_dvd).2 hdiv)
  have htab : ∀ t : Fin 229, let H:ℤ := (t.val:ℤ)-114
      H∣114 → H%3=2 → H= -1 ∨ H=2 ∨ H= -19 ∨ H=38 := by decide +kernel
  let ht : Fin 229 := ⟨(h+114).toNat,by omega⟩
  have eqh : ((ht.val:ℕ):ℤ)-114=h := by dsimp [ht]; omega
  have H := htab ht
  dsimp only at H; rw [eqh] at H
  have cj : IsCoprime j (6:ℤ) := by
    have j6 : j%6=5 := by omega
    exact ⟨-1,(j/6)+1,by omega⟩
  exact ⟨G,H hdiv h3,Int.isCoprime_iff_nat_coprime.mp cj⟩

theorem no_common_radial_plane (A B C x y z : ℤ)
    (old:A^3+B^3+C^3=912) (new:x^3+y^3+z^3=114)
    (primitive:¬(2∣A ∧ 2∣B ∧ 2∣C)) :
    (A+B)*z ≠ (x+y)*C := by
  intro plane
  have co := triple_mod (a:=A) (b:=B) (c:=C) (by rw [old]; decide)
  have pos := Int.gcd_pos_of_ne_zero_right (A+B) (show C≠0 by omega)
  obtain ⟨gn,j,i,pg0,cp,sa0,ca0⟩ := Int.exists_gcd_one' pos
  generalize gg : (gn:ℤ)=g at *
  have pg : 0<g := by omega
  have sa : A+B=g*j := by rw [sa0]; ring
  have ca : C=g*i := by rw [ca0]; ring
  have cr : j*z=(x+y)*i := by
    apply mul_left_cancel₀ pg.ne'
    calc
      g*(j*z)=(A+B)*z := by rw [sa]; ring
      _=(x+y)*C := plane
      _=g*((x+y)*i) := by rw [ca]; ring
  have cp' : IsCoprime j i := Int.isCoprime_iff_gcd_eq_one.mpr cp
  obtain ⟨a,b,be⟩ := cp'
  let h := a*(x+y)+b*z
  have sx : x+y=h*j := by dsimp [h]; linear_combination -(x+y)*be - b*cr
  have cz : z=h*i := by dsimp [h]; linear_combination -z*be + a*cr
  have cop : IsCoprime i j := (Int.isCoprime_iff_gcd_eq_one.mpr cp).symm
  obtain ⟨gc,hc,jc⟩ := small_parameters old new pg cop primitive sa ca sx cz
  let w:=A-B
  let v:=x-y
  let K:=j^3+4*i^3
  have o : 3648=g^3*K+3*j*g*w^2 := by
    calc
      3648=4*(A^3+B^3+C^3) := by rw [old]; decide
      _=(A+B)^3+4*C^3+3*(A+B)*(A-B)^2 := by ring
      _=_ := by rw [sa,ca]; dsimp [K,w]; ring
  have q : 456=h^3*K+3*j*h*v^2 := by
    calc
      456=4*(x^3+y^3+z^3) := by rw [new]; decide
      _=(x+y)^3+4*z^3+3*(x+y)*(x-y)^2 := by ring
      _=_ := by rw [sx,cz]; dsimp [K,v]; ring
  have q' : 456=(j*h)^3+4*h^3*i^3+3*j*h*v^2 := by dsimp [K] at q; linear_combination q
  have mul : 3*g*h*(j*(h*w-g*v)*(h*w+g*v))=456*((2*h)^3-g^3) := by
    linear_combination -(h^3)*o + (g^3)*q
  have hn : h≠0 := by rcases hc with hl|hl|hl|hl <;> omega
  have excl : ∀ ps, row g h ps → False := fun _ R => ruled R pg.ne' hn jc mul rfl rfl q'
  rcases gc with rfl|rfl|rfl|rfl <;> rcases hc with he|he|he|he <;> rw [he] at excl
  · exact excl _ row_1_0
  · exact excl _ row_1_1
  · exact excl _ row_1_2
  · exact excl _ row_1_3
  · exact excl _ row_16_0
  · exact excl _ row_16_1
  · exact excl _ row_16_2
  · exact excl _ row_16_3
  · exact excl _ row_19_0
  · exact excl _ row_19_1
  · exact excl _ row_19_2
  · exact excl _ row_19_3
  · exact excl _ row_304_0
  · exact excl _ row_304_1
  · exact excl _ row_304_2
  · exact excl _ row_304_3

end ThreeCubesResearch.RadialHalfPlane114
#print axioms ThreeCubesResearch.RadialHalfPlane114.no_common_radial_plane
