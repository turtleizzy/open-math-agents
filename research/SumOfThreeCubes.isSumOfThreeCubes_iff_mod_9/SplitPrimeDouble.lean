import PrimeDenominatorClasses
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Data.Fintype.Pigeonhole

/-! Doubling an Eisenstein norm representation of a split prime gives
primitive cancellation on a nonrational flex. -/

namespace ThreeCubesResearch.SplitPrimeDouble
open Polynomial SumOfThreeCubes PrimeDenominatorClasses PrimeDenominatorForms

private theorem split_ge {p : ℕ} (hp : p.Prime) (hs : p%3=1) : 7≤p := by
  by_contra! h; interval_cases p <;> norm_num at *

private theorem root_mod {p : ℕ} (hp : p.Prime) (hs : p%3=1) : ∃ r : ZMod p, r^2+r+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 (by rw [Fintype.card_units,ZMod.card]; omega)
  have ep : u^3=1 := by rw [←hu]; exact pow_orderOf_eq_one _
  have eu : (u:ZMod p)≠1 := by
    intro h; have h1 : u=1 := Units.ext h
    simp [h1] at hu
  have e : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) ep
  refine ⟨u,(mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 by linear_combination e)).resolve_left (sub_ne_zero.mpr eu)⟩

/-- A square grid with sides `⌊√p⌋+1` supplies a nonzero Eisenstein norm
divisible by `p` and smaller than `3p`. Since `2p` is impossible modulo 3,
this gives norm `p`, with one oriented coefficient divisible by 3. -/
theorem oriented_norm {p : ℕ} (hp : p.Prime) (hs : p%3=1) :
    ∃ h b : ℤ, (p:ℤ)=(3*h)^2+3*h*b+b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := root_mod hp hs
  let d := p.sqrt
  let f (v : Fin (d+1) × Fin (d+1)) : ZMod p := (v.1.val:ZMod p)-r*v.2.val
  obtain ⟨i,j,neq,coll⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [d] using Nat.lt_succ_sqrt p)
  let a : ℤ := (i.1.val:ℤ)-j.1.val
  let b : ℤ := (i.2.val:ℤ)-j.2.val
  have nz : ¬(a=0 ∧ b=0) := by
    rintro ⟨h,k⟩; apply neq; apply Prod.ext <;> apply Fin.ext <;> dsimp [a,b] at h k <;> omega
  have em : (a:ZMod p)=r*(b:ZMod p) := by dsimp [f] at coll; dsimp [a,b]; push_cast; linear_combination coll
  have div : (p:ℤ)∣a^2+a*b+b^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; rw [em]; linear_combination (b:ZMod p)^2*hr)
  have pos : 0<a^2+a*b+b^2 := by
    by_contra! h
    apply nz; constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  have ds : d*d<p := (Nat.sqrt_le p).lt_of_ne fun h => (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).not_isSquare ⟨(d:ℤ),by exact_mod_cast h.symm⟩
  have dd : (d:ℤ)*(d:ℤ)<p := by exact_mod_cast ds
  have i1:=i.1.isLt; have i2:=i.2.isLt; have j1:=j.1.isLt; have j2:=j.2.isLt
  have ha : |a|≤d := by dsimp [a]; rw [abs_le]; omega
  have hb : |b|≤d := by dsimp [b]; rw [abs_le]; omega
  have aa := mul_self_le_mul_self (abs_nonneg a) ha
  have bb := mul_self_le_mul_self (abs_nonneg b) hb
  rw [abs_mul_abs_self] at aa bb
  have less : a^2+a*b+b^2<3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨e,he⟩ := div
  have el : 0<e := by by_contra! le; have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(p:ℤ) by positivity) le; omega
  have eh : e<3 := by by_contra! le; nlinarith only [less,he,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr le)]
  have pe : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 hs
  have eq : (p:ℤ)=a^2+a*b+b^2 := by
    rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · omega
    · have em := congrArg (Int.castRingHom (ZMod 3)) he
      have no : ∀ u v : ZMod 3, u^2+u*v+v^2≠2 := by decide +kernel
      exact (no a b (by simpa [pe] using em)).elim
  have res : (a:ZMod 3)^2+(a:ZMod 3)*b+(b:ZMod 3)^2=1 := by simpa [pe] using congrArg (Int.castRingHom (ZMod 3)) eq.symm
  have cases3 : (a:ZMod 3)=0 ∨ (b:ZMod 3)=0 ∨ (-(a:ZMod 3)-b)=0 :=
    (show ∀ u v : ZMod 3, u^2+u*v+v^2=1 → u=0 ∨ v=0 ∨ -u-v=0 by decide +kernel) _ _ res
  rcases cases3 with c|c|c
  · obtain ⟨h,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 c; change a=3*h at ha; exact ⟨h,b,by rw [←ha]; exact eq⟩
  · obtain ⟨h,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 c; change b=3*h at hb; exact ⟨h,a,by rw [←hb]; linear_combination eq⟩
  · obtain ⟨h,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (-a-b) 3).1 (by push_cast; exact c)
    change -a-b=3*h at hd
    exact ⟨h,b,by rw [←hd]; linear_combination eq⟩

private theorem norm_mod {p : ℕ} (hp : p.Prime) (hs : p%3=1) {a b : ℤ} (hn : (p:ℤ)=a^2+a*b+b^2) :
    (a:ZMod p)≠0 ∧ (b:ZMod p)≠0 ∧ (a:ZMod p)-(b:ZMod p)≠0 ∧ (a:ZMod p)+(b:ZMod p)≠0 ∧ (a:ZMod p)^3=(b:ZMod p)^3 := by
  let : Fact p.Prime := ⟨hp⟩
  have p7 := split_ge hp hs
  have pz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have e : (a:ZMod p)^2+(a:ZMod p)*b+(b:ZMod p)^2=0 := by simpa using congrArg (Int.castRingHom (ZMod p)) hn.symm
  have bz : (b:ZMod p)≠0 := by
    intro h
    have az : (a:ZMod p)=0 := by simpa [h] using e
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 az
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
    rw [hu,hv] at hn
    have one : 1=(p:ℤ)*(u^2+u*v+v^2) := by apply mul_left_cancel₀ pz; linear_combination hn
    exact hp.not_dvd_one (by exact_mod_cast (show (p:ℤ)∣1 from ⟨_,one⟩))
  have az : (a:ZMod p)≠0 := by intro h; exact bz (by simpa [h] using e)
  have three : (3:ZMod p)≠0 := by intro h; exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) ((CharP.cast_eq_zero_iff (ZMod p) p 3).1 h)
  refine ⟨az,bz,?_,?_,by linear_combination ((a:ZMod p)-b)*e⟩
  · intro h; rw [sub_eq_zero.mp h] at e; exact (mul_ne_zero three (pow_ne_zero 2 bz)) (by linear_combination e)
  · intro h; exact (pow_ne_zero 2 bz) (by linear_combination e-(a:ZMod p)*h)

private theorem prepare_shift {p : ℕ} (hp : p.Prime) (hs : p%3=1) (A B u : ℤ) (B3 : ¬(3:ℤ)∣B) :
    ∃ l : ℤ, 9*l-B≡0 [ZMOD (p:ℤ)] ∧ A^3+B^2*l-9*B*l^2+27*l^3≡u [ZMOD 9] := by
  let : Fact p.Prime := ⟨hp⟩
  have p7 := split_ge hp hs
  have np : ¬p∣9 := by intro e; have : p∣3 := hp.dvd_of_dvd_pow (show p∣3^2 from e); exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) this
  have nine : (9:ZMod p)≠0 := by intro z; exact np ((CharP.cast_eq_zero_iff (ZMod p) p 9).1 z)
  let v : ZMod 9 := ((u:ZMod 9)-(A:ZMod 9)^3)*(B:ZMod 9)^4
  let w : ZMod p := (B:ZMod p)/9
  obtain ⟨l,h9,hp'⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.2 np).symm v.val w.val
  have el9 : (l:ZMod 9)=v := by simpa using (ZMod.natCast_eq_natCast_iff _ _ 9).2 h9
  have elp : (l:ZMod p)=w := by simpa using (ZMod.natCast_eq_natCast_iff _ _ p).2 hp'
  refine ⟨l,(ZMod.intCast_eq_intCast_iff _ _ p).1 ?_,(ZMod.intCast_eq_intCast_iff _ _ 9).1 ?_⟩
  · push_cast; rw [elp]; dsimp [w]; field_simp; ring
  · push_cast; rw [el9]; dsimp [v]
    have b6 : (B:ZMod 9)^6=1 := by
      have bz : (B:ZMod 9)≠0 ∧ (B:ZMod 9)≠3 ∧ (B:ZMod 9)≠6 := by
        refine ⟨?_,?_,?_⟩ <;> intro h <;> apply B3
        · have e := (ZMod.intCast_eq_intCast_iff B 0 9).1 h; change B%9=0 at e; omega
        · have e := (ZMod.intCast_eq_intCast_iff B 3 9).1 h; change B%9=3 at e; omega
        · have e := (ZMod.intCast_eq_intCast_iff B 6 9).1 h; change B%9=6 at e; omega
      exact (show ∀ v : ZMod 9, v≠0 ∧ v≠3 ∧ v≠6 → v^6=1 by decide +kernel) _ bz
    have z9 : (9:ZMod 9)=0 := by decide
    have z27 : (27:ZMod 9)=0 := by decide
    rw [z9,z27]; linear_combination ((u:ZMod 9)-(A:ZMod 9)^3)*b6

/-- The denominator of the double of `(s(a−b)a,s(a−b)b)` divides `p`.
For `p∤s` it equals `p` and the sum of the numerators is prime to `p`. -/
theorem doubling (a b s : ℤ) :
    let p := a^2+a*b+b^2
    let x := -s*b*(2*a^3+b^3)
    let y := s*a*(a^3+2*b^3)
    x+y=s*(a-b)^3*(a+b) ∧ x^3+y^3=p^3*((s*(a-b)*a)^3+(s*(a-b)*b)^3) := by dsimp; exact ⟨by ring,by ring⟩

private theorem irreducible_core {A B R L : ℤ} (aa : A≠0) (bb : B≠0) (nn : (3*A)^3+B^3≠0) (ll : L≠0)
    (hL : 27*L=(3*A)^3+B^3+R^3) : Irreducible (polynomial L (R^2) (9*R) 27) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have ln : (L:ℚ)≠0 := by exact_mod_cast ll
    rw [show (polynomial L (R^2) (9*R) 27).natDegree=3 by unfold polynomial; compute_degree!]; decide
  intro r hr
  have e : (L:ℚ)*r^3+(R:ℚ)^2*r^2+9*(R:ℚ)*r+27=0 := by simpa [IsRoot,polynomial] using hr
  have ee : (27:ℚ)*L=(3*(A:ℚ))^3+(B:ℚ)^3+(R:ℚ)^3 := by exact_mod_cast hL
  have c : (3*(A:ℚ)*r)^3+((B:ℚ)*r)^3=(-(R:ℚ)*r-9)^3 := by linear_combination 27*e-r^3*ee
  have rn : r≠0 := by rintro rfl; norm_num at e
  have cn : -(R:ℚ)*r-9≠0 := by
    intro h; rw [h] at c
    exact (mul_ne_zero (pow_ne_zero 3 rn) (show (3*(A:ℚ))^3+(B:ℚ)^3≠0 by exact_mod_cast nn)) (by linear_combination c)
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _
    (mul_ne_zero (mul_ne_zero (by decide) (by exact_mod_cast aa)) rn) (mul_ne_zero (by exact_mod_cast bb) rn) cn c

private theorem translated_nonfixed {p : ℕ} {L R : ℤ} (L3 : ¬(3:ℤ)∣L) (Lp : ¬(p:ℤ)∣L)
    (q : ℕ) (hq : q.Prime) (hp : p.Prime) : ∃ i j : ℤ,
    ¬(q:ℤ)∣form L (R^2) (9*R) 27 (1+((9*p:ℕ):ℤ)*i) (0+((9*p:ℕ):ℤ)*j) := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases hm : q∣9*p
  · refine ⟨0,0,?_⟩; simp [form]
    rcases hq.dvd_mul.mp hm with h|h
    · have d : q∣3 := hq.dvd_of_dvd_pow (show q∣3^2 from h)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 d; exact L3
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 h; exact Lp
  have mz : ((9*p:ℕ):ZMod q)≠0 := fun e => hm ((CharP.cast_eq_zero_iff (ZMod q) q _).1 e)
  have z3 : (3:ZMod q)≠0 := by
    intro e; have d := (CharP.cast_eq_zero_iff (ZMod q) q 3).1 e
    exact hm (d.trans ⟨3*p,by ring⟩)
  have z27 : (27:ZMod q)≠0 := by simpa only [show (27:ZMod q)=3^3 by ring] using pow_ne_zero 3 z3
  let i : ℤ := ((-1:ZMod q)/((9*p:ℕ):ZMod q)).val
  have e0 : ((1+((9*p:ℕ):ℤ)*i:ℤ):ZMod q)=0 := by
    simp only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast,i,ZMod.natCast_zmod_val]
    field_simp; ring
  refine ⟨i,1,fun h => ?_⟩
  have ex : (1:ZMod q)+9*(p:ZMod q)*i=0 := by simpa using e0
  have eq : (27:ZMod q)*((9*p:ℕ):ZMod q)^3=0 := by
    simpa [form,ex] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
  exact (mul_ne_zero z27 (pow_ne_zero 3 mz)) eq

/-- With the translated binary cubic prime-values theorem, every split prime
has unbounded prime forbidden cores in either sign class. The numerator pair
reduces to a nonrational flex; the integer output is its rational half. -/
theorem all_split_prime_cores (analytic : TranslatedPrimeValues) {p : ℕ} (hp : p.Prime) (split : p%3=1)
    {u : ℤ} (residueClass : u=4 ∨ u=5) (bound : ℕ) : ∃ (m : ℕ) (x y z : ℤ),
    m.Prime ∧ bound < m ∧ (m:ℤ)≡u [ZMOD 9] ∧ ¬(p:ℤ)∣x+y ∧ (p:ℤ)∣z ∧
    (p:ℤ)^3*(27*(m:ℤ))=x^3+y^3+z^3 ∧ IsSumOfThreeCubes (27*(m:ℤ)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,b,pnorm⟩ := oriented_norm hp split
  let a := 3*h
  let A := h*(a-b)
  let B := b*(a-b)
  have hn : (p:ℤ)=a^2+a*b+b^2 := pnorm
  obtain ⟨az,bz,abn,sum,z3⟩ := norm_mod hp split hn
  have pp : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 split
  have a0 : (a:ZMod 3)=0 := by dsimp [a]; push_cast; rw [show (3:ZMod 3)=0 by decide]; ring
  have b0 : (b:ZMod 3)^2=1 := by simpa [a0,pp] using congrArg (Int.castRingHom (ZMod 3)) hn.symm
  have B3 : ¬(3:ℤ)∣B := by
    intro e; have e' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 e
    unfold B at e'; push_cast at e'; rw [a0] at e'
    exact (one_ne_zero (α:=ZMod 3)) (by linear_combination -e'-b0)
  obtain ⟨l,pl,ul⟩ := prepare_shift hp split A B u B3
  let R := 9*l-B
  let L := A^3+B^2*l-9*B*l^2+27*l^3
  have hL : 27*L=(3*A)^3+B^3+R^3 := by dsimp [L,R]; ring
  have AB : 3*A=a*(a-b) := by dsimp [A,a]; ring
  have R0 : (R:ZMod p)=0 := by simpa [R] using (ZMod.intCast_eq_intCast_iff _ _ p).2 pl
  have Bn : (B:ZMod p)≠0 := by dsimp [B]; push_cast; exact mul_ne_zero bz abn
  have two : (2:ZMod p)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt (by decide) (by have := split_ge hp split; omega : 2<p)) ((CharP.cast_eq_zero_iff _ p 2).1 e)
  have M0 : ((3*A)^3+B^3:ℤ) ≠ 0 := by
    intro e; rw [AB] at e
    have em := congrArg (Int.castRingHom (ZMod p)) e
    simp only [map_add,map_pow,map_mul,map_sub,map_zero,B] at em
    exact (mul_ne_zero two (mul_ne_zero (pow_ne_zero 3 bz) (pow_ne_zero 3 abn))) (by linear_combination em-((a:ZMod p)-b)^3*z3)
  have Mprime : ((3*A:ℤ):ZMod p)^3+(B:ZMod p)^3≠0 := by
    rw [AB]; dsimp [B]; push_cast
    intro e
    exact (mul_ne_zero two (mul_ne_zero (pow_ne_zero 3 bz) (pow_ne_zero 3 abn))) (by linear_combination e-((a:ZMod p)-b)^3*z3)
  have Lp : ¬(p:ℤ)∣L := by
    intro z; have em := congrArg (Int.castRingHom (ZMod p)) hL
    have ez := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 z
    exact Mprime (by simpa [R0,ez] using em.symm)
  have L3 : ¬(3:ℤ)∣L := by change L%9=u%9 at ul; rcases residueClass with rfl|rfl <;> omega
  have cop : IsCoprime L 27 := by
    have cop3 : IsCoprime L 3 := (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2 L3 |>.symm
    exact cop3.pow_right (n:=3)
  have an : A≠0 := by intro z; rw [z] at AB; exact mul_ne_zero az abn (by simpa using congrArg (Int.castRingHom (ZMod p)) AB.symm)
  have bn : B≠0 := by rintro z; simp [z] at Bn
  have ln : L≠0 := fun z => L3 (z ▸ dvd_zero _)
  obtain ⟨m,i,j,mp,above,mi⟩ := analytic L (R^2) (9*R) 27 ln cop (irreducible_core an bn M0 ln hL)
    (9*p) 1 0 (Nat.mul_ne_zero (by decide) hp.ne_zero) (fun q hq => translated_nonfixed L3 Lp q hq hp) bound
  let s := 1+((9*p:ℕ):ℤ)*i
  let k := ((9*p:ℕ):ℤ)*j
  let w := R*s+9*k
  let x := -s*b*(2*a^3+b^3)
  let y := s*a*(a^3+2*b^3)
  have mval : (m:ℤ)=L*s^3+R^2*s^2*k+(9*R)*s*k^2+27*k^3 := by simpa [form,s,k] using mi.symm
  have target : 27*(m:ℤ)=(s*(a-b)*a)^3+(s*(a-b)*b)^3+w^3 := by
    dsimp only [w]; dsimp only [B] at hL
    linear_combination 27*mval+s^3*hL+s^3*((3*A)^2+(3*A)*(a*(a-b))+(a*(a-b))^2)*AB
  have residue : (m:ℤ)≡u [ZMOD 9] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 9).1
    have e := congrArg (Int.castRingHom (ZMod 9)) mval
    have sz : (s:ZMod 9)=1 := by dsimp [s]; push_cast; rw [show (9:ZMod 9)=0 by decide]; ring
    have kz : (k:ZMod 9)=0 := by dsimp [k]; push_cast; rw [show (9:ZMod 9)=0 by decide]; ring
    exact (show ((m:ℤ):ZMod 9)=L by simpa [sz,kz] using e).trans ((ZMod.intCast_eq_intCast_iff _ _ 9).2 ul)
  obtain ⟨su,du⟩ := doubling a b s
  change x+y=s*(a-b)^3*(a+b) at su
  change x^3+y^3=(a^2+a*b+b^2)^3*((s*(a-b)*a)^3+(s*(a-b)*b)^3) at du
  rw [←hn] at du
  have s1 : (s:ZMod p)=1 := by simp [s]
  have prim : ¬(p:ℤ)∣x+y := by
    intro e; rw [su] at e
    have em := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 e
    exact (mul_ne_zero (pow_ne_zero 3 abn) sum) (by simpa [s1] using em)
  exact ⟨m,x,y,(p:ℤ)*w,mp,above,residue,prim,⟨w,rfl⟩,by linear_combination (p:ℤ)^3*target-du,
    ⟨s*(a-b)*a,s*(a-b)*b,w,target⟩⟩

end ThreeCubesResearch.SplitPrimeDouble
