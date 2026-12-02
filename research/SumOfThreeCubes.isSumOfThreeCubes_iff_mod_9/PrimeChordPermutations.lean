import PrimeChordDirections

/-! A boundary tangent plane excludes at most two of the six
coordinate permutations under three cubic-nonresidue conditions. -/
namespace ThreeCubesResearch.PrimeChordPermutations
variable {K : Type*} [Field K]

def cube (x : K) := ∃ y : K,x=y^3
def corr (x y z a b c : K) := x*a+y*b+z*c
def discr (a b c : K) := a^2+b^2+c^2-a*b-b*c-c*a

private theorem quad_equal (a b c : K) (h : a+b+c=0) (d : discr a b c=0)
    (h3 : (3:K)≠0) : a^3=b^3 ∧ b^3=c^3 := by
  have e : 3*(a*b+b*c+c*a)=0 := by dsimp [discr] at d; linear_combination (a+b+c)*h-d
  have eq := (mul_eq_zero.mp e).resolve_left h3
  constructor
  · linear_combination (a-b)*(a+b)*h-(a-b)*eq
  · linear_combination (b-c)*(b+c)*h-(b-c)*eq

private theorem cyc_discr (x y z a b c : K)
    (d0 : corr x y z a b c=0) (d1 : corr x y z b c a=0) (d2 : corr x y z c a b=0) :
    discr x y z=0 ∨ a=b ∧ b=c := by
  dsimp [corr] at *
  have ab : discr x y z*(a-b)=0 := by
    dsimp [discr]; linear_combination (x-y)*d0+(z-x)*d1+(y-z)*d2
  have bc : discr x y z*(b-c)=0 := by
    dsimp [discr]; linear_combination (x-y)*d1+(z-x)*d2+(y-z)*d0
  by_cases zero : discr x y z=0
  · exact Or.inl zero
  exact Or.inr ⟨sub_eq_zero.mp ((mul_eq_zero.mp ab).resolve_left zero),
    sub_eq_zero.mp ((mul_eq_zero.mp bc).resolve_left zero)⟩

private theorem bdry_equal {u v w : K} (b : u^3+v^3+w^3=0)
    (nz : u≠0 ∨ v≠0 ∨ w≠0) (h3 : (3:K)≠0)
    (a : u^6=v^6) (c : v^6=w^6) : False := by
  have split (x y : K) (h : x^6=y^6) : x^3=y^3 ∨ x^3= -y^3 := by
    have e : (x^3-y^3)*(x^3+y^3)=0 := by linear_combination h
    rcases mul_eq_zero.mp e with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr (eq_neg_of_add_eq_zero_left e)
  have v0 : v^3=0 := by
    rcases split u v a with e|e <;> rcases split w v c.symm with f|f <;> rw [e,f] at b
    · apply (mul_eq_zero.mp (show 3*v^3=0 by linear_combination b)).resolve_left h3
    · linear_combination b
    · linear_combination b
    · linear_combination -b
  have vz : v=0 := by simpa using v0
  have uz : u=0 := by simpa [vz] using a
  have wz : w=0 := by simpa [vz] using c.symm
  exact nz.elim (fun h => h uz) (fun e => e.elim (fun h => h vz) (fun h => h wz))

private theorem boundary_const {u v w : K} (bd : u^3+v^3+w^3=0)
    (nz : u≠0 ∨ v≠0 ∨ w≠0) (h3 : (3:K)≠0)
    (a : u^2=v^2) (c : v^2=w^2) : False := by
  apply bdry_equal bd nz h3
  · convert congrArg (fun t:K=>t^3) a using 1 <;> ring
  · convert congrArg (fun t:K=>t^3) c using 1 <;> ring

theorem cyclic {u v w a b c m : K} (h3 : (3:K)≠0)
    (bd : u^3+v^3+w^3=0) (nz : u≠0 ∨ v≠0 ∨ w≠0)
    (af : a^3+b^3+c^3=m) (notThree : ¬∃x:K,m=3*x^3)
    (d0 : corr (u^2) (v^2) (w^2) a b c=0)
    (d1 : corr (u^2) (v^2) (w^2) b c a=0)
    (d2 : corr (u^2) (v^2) (w^2) c a b=0) : False := by
  rcases cyc_discr _ _ _ _ _ _ d0 d1 d2 with d|⟨r,s⟩
  · have da := cyc_discr a b c (u^2) (v^2) (w^2)
        (by simpa [corr,mul_comm] using d0)
        (by dsimp [corr] at *; linear_combination d2)
        (by dsimp [corr] at *; linear_combination d1)
    rcases da with da|⟨e,g⟩
    · have su : (a+b+c)*(u^2+v^2+w^2)=0 := by
        dsimp [corr] at d0 d1 d2
        linear_combination d0+d1+d2
      rcases mul_eq_zero.mp su with h|h
      · obtain ⟨ab,bc⟩ := quad_equal _ _ _ h da h3
        exact notThree ⟨a,by linear_combination -af-ab*2-bc⟩
      · obtain ⟨e,g⟩ := quad_equal _ _ _ h d h3
        exact bdry_equal bd nz h3 (by simpa [←pow_mul] using e) (by simpa [←pow_mul] using g)
    · exact boundary_const bd nz h3 e g
  · exact notThree ⟨a,by subst b; subst c; linear_combination -af⟩

private theorem repeated {u v w : K} (bd : u^3+v^3+w^3=0)
    (nz : u≠0 ∨ v≠0 ∨ w≠0) (n2 : ¬cube (2:K))
    (eqn : u^2=v^2) : u≠0 ∧ v= -u ∧ w=0 := by
  have split : (u-v)*(u+v)=0 := by linear_combination eqn
  have nzU : u≠0 := by
    rintro rfl
    have vz : v=0 := by simpa using eqn.symm
    have wz : w=0 := by simpa [vz] using bd
    exact nz.elim (fun h=>h rfl) (fun e=>e.elim (fun h=>h vz) (fun h=>h wz))
  rcases mul_eq_zero.mp split with e|e
  · have ev := sub_eq_zero.mp e
    exfalso
    apply n2
    refine ⟨-w/u,?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 3 nzU)).mpr
    rw [←ev] at bd
    linear_combination bd
  · have ev : v= -u := by linear_combination e
    have pw : w^3=0 := by rw [ev] at bd; linear_combination bd
    exact ⟨nzU,ev,by simpa using pw⟩

theorem mixed {u v w a b c m : K} (h3 : (3:K)≠0)
    (bd : u^3+v^3+w^3=0) (nz : u≠0 ∨ v≠0 ∨ w≠0)
    (af : a^3+b^3+c^3=m) (n2 : ¬cube (2:K)) (nm : ¬cube m)
    (n3 : ¬∃x:K,m=3*x^3)
    (d0 : corr (u^2) (v^2) (w^2) a b c=0)
    (d1 : corr (u^2) (v^2) (w^2) b a c=0)
    (d2 : corr (u^2) (v^2) (w^2) a c b=0) : False := by
  dsimp [corr] at d0 d1 d2
  have h01 : (u^2-v^2)*(a-b)=0 := by linear_combination d0-d1
  have h12 : (v^2-w^2)*(b-c)=0 := by linear_combination d0-d2
  rcases mul_eq_zero.mp h01 with e|e <;> rcases mul_eq_zero.mp h12 with f|f
  · exact boundary_const bd nz h3 (sub_eq_zero.mp e) (sub_eq_zero.mp f)
  · obtain ⟨hu,vv,ww⟩ := repeated bd nz n2 (sub_eq_zero.mp e)
    have bc := sub_eq_zero.mp f
    have h : u^2*(a+b)=0 := by rw [vv,ww] at d0; linear_combination d0
    have neg := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hu)
    apply nm; exact ⟨b,by rw [eq_neg_of_add_eq_zero_left neg,←bc] at af; linear_combination -af⟩
  · obtain ⟨hv,ww,uu⟩ := repeated (u:=v) (v:=w) (w:=u) (by linear_combination bd) (by tauto) n2 (sub_eq_zero.mp f)
    have ab := sub_eq_zero.mp e
    have h : v^2*(b+c)=0 := by rw [ww,uu] at d0; linear_combination d0
    have neg := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hv)
    apply nm; exact ⟨a,by rw [eq_neg_of_add_eq_zero_left neg] at af; linear_combination -af⟩
  · apply n3
    have ab := sub_eq_zero.mp e
    have bc := sub_eq_zero.mp f
    exact ⟨a,by rw [←bc,←ab] at af; linear_combination -af⟩

def tests (u v w a b c : K) : Fin 6 → K :=
  ![corr (u^2) (v^2) (w^2) a b c,corr (u^2) (v^2) (w^2) a c b,
    corr (u^2) (v^2) (w^2) b a c,corr (u^2) (v^2) (w^2) b c a,
    corr (u^2) (v^2) (w^2) c a b,corr (u^2) (v^2) (w^2) c b a]

/-- Every triple of candidate permutations contains a transverse one. -/
theorem three (u v w a b c m : K) (h3 : (3:K)≠0)
    (bd : u^3+v^3+w^3=0) (nz : u≠0 ∨ v≠0 ∨ w≠0)
    (af : a^3+b^3+c^3=m) (n2 : ¬cube (2:K)) (nm : ¬cube m)
    (n3 : ¬∃x:K,m=3*x^3) (i j k : Fin 6) (ij : i<j) (jk : j<k)
    (I : tests u v w a b c i=0) (J : tests u v w a b c j=0)
    (Kz : tests u v w a b c k=0) : False := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first | revert ij; decide | revert jk; decide | skip
  all_goals dsimp [tests,corr] at I J Kz
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=a) (b:=b) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=a) (b:=b) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I)
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=a) (b:=c) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=a) (b:=c) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=b) (b:=a) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=a) (b:=b) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=b) (b:=a) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz)
  · exact cyclic (u:=u) (v:=v) (w:=w) (a:=a) (b:=b) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=b) (b:=c) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination I)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=c) (b:=a) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=b) (b:=a) (c:=c) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=a) (b:=c) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J)
  · exact cyclic (u:=u) (v:=v) (w:=w) (a:=a) (b:=c) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=c) (b:=a) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=v) (v:=u) (w:=w) (a:=c) (b:=b) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I)
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=c) (b:=a) (c:=b) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=b) (b:=c) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination J)
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=b) (b:=c) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I)
  · exact mixed (u:=u) (v:=w) (w:=v) (a:=c) (b:=b) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination J) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination Kz)
  · exact mixed (u:=u) (v:=v) (w:=w) (a:=c) (b:=b) (c:=a) h3 (by linear_combination bd) (by tauto) (by linear_combination af) n2 nm n3
      (by dsimp [corr]; linear_combination Kz) (by dsimp [corr]; linear_combination I) (by dsimp [corr]; linear_combination J)

noncomputable def bad (u v w a b c : K) : Finset (Fin 6) :=
  open Classical in Finset.univ.filter fun i => tests u v w a b c i=0

theorem at_most_two (u v w a b c m : K) (h3 : (3:K)≠0)
    (bd : u^3+v^3+w^3=0) (nz : u≠0 ∨ v≠0 ∨ w≠0)
    (af : a^3+b^3+c^3=m) (n2 : ¬cube (2:K)) (nm : ¬cube m)
    (n3 : ¬∃x:K,m=3*x^3) : (bad u v w a b c).card≤2 := by
  classical
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj hk
  have ex := three u v w a b c m h3 bd nz af n2 nm n3
  rcases lt_or_gt_of_ne ij with a1|a1 <;> rcases lt_or_gt_of_ne ik with a2|a2 <;>
    rcases lt_or_gt_of_ne jk with a3|a3 <;>
    first | exact ex _ _ _ a1 a3 hi hj hk | exact ex _ _ _ a2 a3 hi hk hj |
      exact ex _ _ _ a1 a2 hj hi hk | exact ex _ _ _ a3 a2 hj hk hi |
      exact ex _ _ _ a2 a1 hk hi hj | exact ex _ _ _ a3 a1 hk hj hi

theorem two_survive (S T : Finset (Fin 6)) (hS : S.card≤2) (hT : T.card≤2) :
    2≤(Finset.univ \ (S ∪ T)).card := by
  rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  have ub := Finset.card_union_le S T
  change 2≤6-(S ∪ T).card
  omega

#print axioms cyclic
#print axioms mixed
#print axioms three
#print axioms at_most_two
#print axioms two_survive
end ThreeCubesResearch.PrimeChordPermutations
