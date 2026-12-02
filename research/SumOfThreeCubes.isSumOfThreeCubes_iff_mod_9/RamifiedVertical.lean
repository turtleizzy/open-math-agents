module

public import RamifiedVerticalSeeds
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ThreeCubesResearch.RamifiedVertical

/-- An affine sum of three integer cubes, with the same witness order as the catalogue. -/
public def ThreeCubes (n : ℤ) : Prop := ∃ x y z : ℤ, n=x^3+y^3+z^3

public def core (u d w : ℤ) : ℤ := w^3+d*(u^2-3*d*u+9*d^2)

private theorem cube_res (x : ℤ) : (x%3=0 ∧ x^3%9=0) ∨ x^3%9=1 ∨ x^3%9=8 := by
  have h : x^3%9=(x%9)^3%9 := (Int.ModEq.pow 3 (show x≡x%9 [ZMOD 9] by simp [Int.ModEq]))
  have l := Int.emod_nonneg x (by norm_num : (9:ℤ)≠0)
  have u := Int.emod_lt_of_pos x (by norm_num : (0:ℤ)<9)
  interval_cases e : x%9 <;> norm_num [e] at h <;> omega

private theorem unit {d : ℤ} (dp : 0<d) (ns : ¬IsSquare d) :
    ∃ p q : ℤ, 1<p ∧ 0<q ∧ p^2-d*q^2=1 ∧ p≡1 [ZMOD 6] ∧ q≡0 [ZMOD 6] := by
  have n36 : ¬IsSquare (36*d) := by
    rintro ⟨r,hr⟩
    have zz : (r:ZMod 6)*(r:ZMod 6)=0 := by
      have m := congrArg (fun t : ℤ => (t:ZMod 6)) hr
      push_cast at m
      have zero36 : (36:ZMod 6)=0 := by decide
      simpa [zero36] using m.symm
    have z0 := (show ∀ a:ZMod 6, a*a=0 → a=0 by decide +kernel) _ zz
    obtain ⟨t,rt⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r 6).1 z0
    rw [rt] at hr
    norm_num at hr
    exact ns ⟨t,by nlinarith only [hr]⟩
  obtain ⟨e,ex,ey⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (show 0<36*d by positivity) n36
  refine ⟨1+72*d*e.y^2,12*e.x*e.y,by nlinarith [mul_pos dp (sq_pos_of_pos ey)],by positivity,?_,?_,?_⟩
  · linear_combination -144*d*e.y^2*e.prop
  · exact Int.modEq_iff_dvd.2 ⟨-12*d*e.y^2,by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨-2*e.x*e.y,by ring⟩

private theorem orbit {s h p q v r : ℤ} (sp : 0<s) (hn : h<0)
    (pp : 1<p) (qp : 0<q) (eq : p^2-(-s*h)*q^2=1)
    (p6 : p≡1 [ZMOD 6]) (q6 : q≡0 [ZMOD 6])
    (vp : 0≤v) (rp : 0≤r) (nn : 0<v+r) (k : ℕ) :
    ∃ V R : ℤ, (k:ℤ)≤V ∧ (k:ℤ)≤R ∧ 0<V+R ∧ V≡v [ZMOD 6] ∧ R≡r [ZMOD 6] ∧
      s*V^2+h*R^2=s*v^2+h*r^2 := by
  induction k with
  | zero => exact ⟨v,r,by simpa,by simpa,nn,Int.ModEq.refl _,Int.ModEq.refl _,rfl⟩
  | succ k ih =>
    obtain ⟨V,R,Vk,Rk,vR,V6,R6,nrm⟩ := ih
    let z := p*V-h*q*R
    let w := s*q*V+p*R
    have vl : 0≤V := (Int.natCast_nonneg k).trans Vk
    have rl : 0≤R := (Int.natCast_nonneg k).trans Rk
    have hs : 1≤s*q := by exact Int.add_one_le_iff.mpr (mul_pos sp qp)
    have hh : 1≤ -h*q := by exact Int.add_one_le_iff.mpr (mul_pos (by omega) qp)
    have zl : V<z := by dsimp [z]; nlinarith only [mul_nonneg (by omega : 0≤p-2) vl, mul_nonneg (by omega : 0≤ -h*q-1) rl,vR]
    have wl : R<w := by dsimp [w]; nlinarith only [mul_nonneg (by omega : 0≤p-2) rl, mul_nonneg (by omega : 0≤s*q-1) vl,vR]
    refine ⟨z,w,by push_cast;omega,by push_cast;omega,by omega,?_,?_,?_⟩
    · simpa [z] using (p6.mul V6).sub ((q6.mul_left h).mul R6)
    · simpa [w] using ((q6.mul_left s).mul V6).add (p6.mul R6)
    · dsimp [w,z]; linear_combination (s*V^2+h*R^2)*eq+nrm

/-- Every residual congruent to 3 or −3 admits a four-cube representation
with all four magnitudes arbitrarily large, in an explicitly available Pell orbit. -/
public theorem large_four (D B : ℤ) (hr : D%9=3 ∨ D%9=6) :
    ∃ a b c e : ℤ, B < |a| ∧ B < |b| ∧ B < |c| ∧ B < |e| ∧ a^3+b^3+c^3+e^3=D := by
  obtain ⟨seed⟩ := hasSeed D (by omega) (by omega)
  let s := seed.a+seed.b; let h := seed.c+seed.e
  let v := |seed.a-seed.b|; let r := |seed.c-seed.e|
  have sp : 0<s := seed.pos; have hn : h<0 := seed.neg
  have vp : 0≤v := abs_nonneg _; have rp : 0≤r := abs_nonneg _
  have nn : 0<v+r := by
    by_contra! hbad
    have av : |seed.a-seed.b|=0 := by change v=0; omega
    have ar : |seed.c-seed.e|=0 := by change r=0; omega
    have ab := abs_eq_zero.mp av; have ce := abs_eq_zero.mp ar
    have e1 : seed.a=seed.b := by omega
    have e2 : seed.c=seed.e := by omega
    have sv := seed.value; rw [e1,e2] at sv
    have hb1 := cube_res seed.b; have hb2 := cube_res seed.e
    omega
  obtain ⟨p,q,pp,qp,eq,p6,q6⟩ := unit (d:=-s*h) (mul_pos_of_neg_of_neg (by omega) hn) seed.nonsquare
  let k := (2*|B|+|s|+|h|+2).toNat
  have il : (k:ℤ)=2*|B|+|s|+|h|+2 := Int.toNat_of_nonneg (by positivity)
  obtain ⟨V,R,Vk,Rk,_,V6,R6,nrm⟩ := orbit sp hn pp qp eq p6 q6 vp rp nn k
  have vp2 : v%2=s%2 := by
    dsimp [v,s]
    rcases le_total 0 (seed.a-seed.b) with hl|hl
    · rw [abs_of_nonneg hl]; omega
    · rw [abs_of_nonpos hl]; omega
  have rp2 : r%2=h%2 := by
    dsimp [r,h]
    rcases le_total 0 (seed.c-seed.e) with hl|hl
    · rw [abs_of_nonneg hl]; omega
    · rw [abs_of_nonpos hl]; omega
  change V%6=v%6 at V6; change R%6=r%6 at R6
  let a := (s+V)/2; let b := (s-V)/2; let c := (h+R)/2; let e := (h-R)/2
  have a2 : 2*a=s+V := by dsimp [a]; omega
  have b2 : 2*b=s-V := by dsimp [b]; omega
  have c2 : 2*c=h+R := by dsimp [c]; omega
  have e2 : 2*e=h-R := by dsimp [e]; omega
  have large {z : ℤ} (h1 : B<z ∨ z< -B) : B < |z| := by
    rcases h1 with hl|hl
    · exact hl.trans_le (le_abs_self _)
    · exact (show B< -z by omega).trans_le (neg_le_abs _)
  have bs := le_abs_self B
  rw [abs_of_pos sp,abs_of_neg hn] at il
  rw [il] at Vk Rk
  refine ⟨a,b,c,e,large (Or.inl (by omega)),large (Or.inr (by omega)),large (Or.inl (by omega)),large (Or.inr (by omega)),?_⟩
  have id (x y : ℤ) : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring
  have pwr : v^2=(seed.a-seed.b)^2 := sq_abs _
  have pwr' : r^2=(seed.c-seed.e)^2 := sq_abs _
  have ab1 : a+b=s := by omega
  have ab2 : a-b=V := by omega
  have ce1 : c+e=h := by omega
  have ce2 : c-e=R := by omega
  have i1 := id a b; rw [ab1,ab2] at i1
  have i2 := id c e; rw [ce1,ce2] at i2
  rw [pwr,pwr'] at nrm
  dsimp [s,h] at i1 i2 nrm
  have ez : 4*(a^3+b^3+c^3+e^3-D)=0 := by
    linear_combination i1+i2-id seed.a seed.b-id seed.c seed.e+3*nrm+4*seed.value
  omega

/-- The unique multiple-of-three coordinate gives W. -/
public theorem unlimited (D B : ℤ) (hr : D%9=3 ∨ D%9=6) :
    ∃ W : ℤ, B < |W| ∧ 3∣W ∧ ThreeCubes (W^3+D) := by
  obtain ⟨a,b,c,e,al,bl,cl,el,eq⟩ := large_four D B hr
  have ha := cube_res a; have hb := cube_res b; have hc := cube_res c; have he := cube_res e
  have has : 3∣a ∨ 3∣b ∨ 3∣c ∨ 3∣e := by omega
  rcases has with h|h|h|h
  · exact ⟨-a,by simpa using al,by simpa using h,b,c,e,by linear_combination -eq⟩
  · exact ⟨-b,by simpa using bl,by simpa using h,a,c,e,by linear_combination -eq⟩
  · exact ⟨-c,by simpa using cl,by simpa using h,a,b,e,by linear_combination -eq⟩
  · exact ⟨-e,by simpa using el,by simpa using h,a,b,c,by linear_combination -eq⟩

/-- Every old pair with an exactly once ramified pair-sum parameter allows
arbitrarily large genuinely integral cancellations in its zero-residue third branch. -/
public theorem fixed_input_pair (u d B : ℤ) (hu : ¬3∣u) (hd : d%9=3 ∨ d%9=6) :
    ∃ W : ℤ, B < |W| ∧ 3∣W ∧
      (core u d W)%9=d%9 ∧
      27*core u d W=(u+3*d)^3+(6*d-u)^3+(3*W)^3 ∧
      ThreeCubes (core u d W) := by
  let D := d*(u^2-3*d*u+9*d^2)
  have su : u^2%3=1 := by
    have hp := (Int.ModEq.pow 2 (show u≡u%3 [ZMOD 3] by simp [Int.ModEq]))
    have e : u%3=1 ∨ u%3=2 := by omega
    change u^2%3=(u%3)^2%3 at hp
    rcases e with e|e <;> rw [e] at hp <;> exact hp
  obtain ⟨j,dj⟩ : 3∣d := by omega
  obtain ⟨k,uk⟩ : 3∣u^2-1 := by omega
  have dm : D≡d [ZMOD 9] := by
    apply Int.modEq_iff_dvd.2
    refine ⟨-j*k+3*j^2*u-27*j^3,?_⟩
    dsimp [D]; rw [dj]; linear_combination -3*j*uk
  change D%9=d%9 at dm
  obtain ⟨W,wb,w3,rep⟩ := unlimited D B (by omega)
  refine ⟨W,wb,w3,?_,by unfold core; ring,rep⟩
  obtain ⟨v,wv⟩ := w3
  have wc : 9∣W^3 := ⟨3*v^3,by rw [wv];ring⟩
  change (W^3+D)%9=d%9; omega

#print axioms fixed_input_pair
#print axioms large_four
#print axioms unlimited
end ThreeCubesResearch.RamifiedVertical
