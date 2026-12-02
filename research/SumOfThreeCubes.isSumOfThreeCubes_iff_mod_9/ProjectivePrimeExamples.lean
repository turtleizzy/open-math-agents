import ProjectivePrimeDirections
import InteriorPrimeLucas

/-! A globally split prime direction from the explicit Richmond point in each
of the seven admissible residue classes. All integer and primality data are
checked by the kernel. -/
namespace ThreeCubesResearch.ProjectivePrimeExamples
open CubeDescentFamily PrimitiveLinePrimeDirection RichmondPrimeSquareCriterion ProjectivePrimeDirections

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_35521 : Nat.Prime 35521 :=
  InteriorPrimeLucas.certify 35521 7 16 [2,2,2,2,2,2,3,5,37]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_5,prime_37]) (by decide) (by decide)
private theorem prime_330128906069 : Nat.Prime 330128906069 :=
  InteriorPrimeLucas.certify 330128906069 2 39 [2,2,13,367,487,35521]
    (by decide) (by decide) (by simp [prime_2,prime_13,prime_367,prime_487,prime_35521]) (by decide) (by decide)
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 :=
  InteriorPrimeLucas.certify 3121 7 12 [2,2,2,2,3,5,13]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_5,prime_13]) (by decide) (by decide)
private theorem prime_121438111 : Nat.Prime 121438111 :=
  InteriorPrimeLucas.certify 121438111 3 27 [2,3,5,1297,3121]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_5,prime_1297,prime_3121]) (by decide) (by decide)
private theorem prime_20401602649 : Nat.Prime 20401602649 :=
  InteriorPrimeLucas.certify 20401602649 22 35 [2,2,2,3,7,121438111]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_7,prime_121438111]) (by decide) (by decide)
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_236881 : Nat.Prime 236881 :=
  InteriorPrimeLucas.certify 236881 13 18 [2,2,2,2,3,3,5,7,47]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_5,prime_7,prime_47]) (by decide) (by decide)
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_285023 : Nat.Prime 285023 :=
  InteriorPrimeLucas.certify 285023 5 19 [2,17,83,101]
    (by decide) (by decide) (by simp [prime_2,prime_17,prime_83,prime_101]) (by decide) (by decide)
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_512767 : Nat.Prime 512767 :=
  InteriorPrimeLucas.certify 512767 3 19 [2,3,3,61,467]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_61,prime_467]) (by decide) (by decide)
private theorem prime_292300777283 : Nat.Prime 292300777283 :=
  InteriorPrimeLucas.certify 292300777283 2 39 [2,285023,512767]
    (by decide) (by decide) (by simp [prime_2,prime_285023,prime_512767]) (by decide) (by decide)
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_13711 : Nat.Prime 13711 :=
  InteriorPrimeLucas.certify 13711 6 14 [2,3,5,457]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_5,prime_457]) (by decide) (by decide)
private theorem prime_81744983 : Nat.Prime 81744983 :=
  InteriorPrimeLucas.certify 81744983 5 27 [2,11,271,13711]
    (by decide) (by decide) (by simp [prime_2,prime_11,prime_271,prime_13711]) (by decide) (by decide)
private theorem prime_163489967 : Nat.Prime 163489967 :=
  InteriorPrimeLucas.certify 163489967 5 28 [2,81744983]
    (by decide) (by decide) (by simp [prime_2,prime_81744983]) (by decide) (by decide)
private theorem prime_1409 : Nat.Prime 1409 := by norm_num
private theorem prime_3637 : Nat.Prime 3637 :=
  InteriorPrimeLucas.certify 3637 2 12 [2,2,3,3,101]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_101]) (by decide) (by decide)
private theorem prime_14549 : Nat.Prime 14549 :=
  InteriorPrimeLucas.certify 14549 2 14 [2,2,3637]
    (by decide) (by decide) (by simp [prime_2,prime_3637]) (by decide) (by decide)
private theorem prime_860980723 : Nat.Prime 860980723 :=
  InteriorPrimeLucas.certify 860980723 2 30 [2,3,7,1409,14549]
    (by decide) (by decide) (by simp [prime_2,prime_3,prime_7,prime_1409,prime_14549]) (by decide) (by decide)

private theorem certify (n : ℤ) (O V : Vector) (e q m k S a b x y z : ℤ)
    (pr : q.natAbs.Prime) (check : a*(3*D n)+b*e=1 ∧ x*V 0+y*V 1+z*V 2=1 ∧
      (∀i,source (3*D n) e O V i=P n i) ∧ total V=(3*D n)*(3*q) ∧
      3*polar V O+e*(3*q)=(3*D n)*(3*m) ∧
      3*polar O V+e*(3*m)=(3*D n)*(3*k) ∧ n-total O=e*(3*k) ∧ S^2=m^2-4*q*k) :
    split n := by
  obtain ⟨dbez,vbez,old,lc,mc,ln,nc,sq⟩ := check
  exact ⟨O,V,e,q,m,k,S,⟨a,b,dbez⟩,⟨x,y,z,vbez⟩,funext old,
    ⟨lc,mc,ln,nc⟩,Int.prime_iff_natAbs_prime.mpr pr,sq⟩

theorem target_36 : split 36 :=
  certify 36 ![300553,-335309,355417] ![-300482,335234,-355377] 34675 (-330128906069) 660307222566 (-330178316497) 49410428 (-8669) 8668 (-9871279152) (-8847973960) (-1)
    prime_330128906069 (by decide +kernel)

theorem target_28 : split 28 :=
  certify 28 ![-132484,153344,5229] ![132487,-153343,-5229] 20923 (-20401602649) 40802945538 (-20401342889) 259760 (-5231) 5230 (-10889) (-9408) 0
    prime_20401602649 (by decide +kernel)

theorem target_2 : split 2 :=
  certify 2 ![359,-345,-177] ![-310,298,153] 107 911 (-1972) 1061 150 (-23) 20 1900 1976 1
    prime_911 (by decide +kernel)

theorem target_3 : split 3 :=
  certify 3 ![77,-201,550] ![-73,196,-546] 221 (-236881) 476264 (-239383) 2502 110 (-109) 51 19 0
    prime_236881 (by decide +kernel)

theorem target_60 : split 60 :=
  certify 60 ![-741084,789352,-36253] ![741083,-789347,36249] 96671 (-292300777283) 584603856142 (-292303078859) 2301576 (-12084) 12083 216848 203589 0
    prime_292300777283 (by decide +kernel)

theorem target_34 : split 34 :=
  certify 34 ![-41207,44005,-4219] ![41212,-44008,4215] 30931 (-163489967) 326948040 (-163458073) 31894 (-1406) 1405 4396234 4116924 (-1)
    prime_163489967 (by decide +kernel)

theorem target_35 : split 35 :=
  certify 35 ![-54603,62783,1638] ![54605,-62780,-1638] 32783 (-860980723) 1721978776 (-860998053) 17330 11474 (-11467) (-2872175) (-2498170) (-2)
    prime_860980723 (by decide +kernel)

#print axioms target_36
#print axioms target_2
end ThreeCubesResearch.ProjectivePrimeExamples
