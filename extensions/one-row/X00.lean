import Jagged
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
theorem push {F : Family} {S : List Family} (x : Wins F) (y : All S) : All (F::S) := by
  intro g h
  rcases List.mem_cons.mp h with rfl|k
  · exact x
  exact y g k
theorem emptyBook : All [] := by simp [All]
def g0 : Family := [[13,14,15]]
theorem w0 : Wins g0 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,14,13,13,0]) (by decide +kernel) (push noGoals emptyBook)
def g1 : Family := [[8,12,16],[13,14,15,16]]
theorem w1 : Wins g1 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,16,16,16,16,264]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g2 : Family := [[12,16],[13,14,15,16]]
theorem w2 : Wins g2 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,16,16,16,16,268]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g3 : Family := [[13,14,15,16]]
theorem w3 : Wins g3 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,14,13,13,13]) (by decide +kernel) (push noGoals emptyBook)
def g4 : Family := [[9,11]]
theorem w4 : Wins g4 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g5 : Family := [[14,15,16]]
theorem w5 : Wins g5 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,14,14]) (by decide +kernel) (push noGoals emptyBook)
def g6 : Family := [[13,15,16]]
theorem w6 : Wins g6 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,13,13]) (by decide +kernel) (push noGoals emptyBook)
def g7 : Family := [[13,14,16]]
theorem w7 : Wins g7 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,14,13,0,13]) (by decide +kernel) (push noGoals emptyBook)
def g8 : Family := [[9,11,12],[8,12,16],[13,14,15,16]]
theorem w8 : Wins g8 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,12,12,0,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g9 : Family := [[8,16],[13,14,15,16]]
theorem w9 : Wins g9 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,0,16,16,16,264]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g10 : Family := [[14,15]]
theorem w10 : Wins g10 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,14,0]) (by decide +kernel) (push noGoals emptyBook)
def g11 : Family := [[8,12,16],[14,15,16]]
theorem w11 : Wins g11 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,16,0,16,16,264]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g12 : Family := [[13,15]]
theorem w12 : Wins g12 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,13,0]) (by decide +kernel) (push noGoals emptyBook)
def g13 : Family := [[8,12,16],[13,15,16]]
theorem w13 : Wins g13 := branching (S:=[[],g12]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,16,16,0,16,264]) (by decide +kernel) (push noGoals (push w12 emptyBook))
def g14 : Family := [[13,14]]
theorem w14 : Wins g14 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,14,13,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g15 : Family := [[8,12,16],[13,14,16]]
theorem w15 : Wins g15 := branching (S:=[[],g14]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,16,16,16,0,264]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g16 : Family := [[8,12],[13,14,15]]
theorem w16 : Wins g16 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,264,520,776,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g17 : Family := [[6,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w17 : Wins g17 := branching (S:=[g1,g2,g8,g9,g11,g13,g15,g16]) (c:=[0,0,0,0,0,0,10,0,266,10,518,10,778,1034,1290,1546,1802]) (by decide +kernel) (push w1 (push w2 (push w8 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g18 : Family := [[4,8,12,16],[13,14,15,16]]
theorem w18 : Wins g18 := branching (S:=[[],g0]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,16,16,16,260]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g19 : Family := [[4,12,16],[13,14,15,16]]
theorem w19 : Wins g19 := branching (S:=[[],g0]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,16,16,16,16,260]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g20 : Family := [[4,8,16],[13,14,15,16]]
theorem w20 : Wins g20 := branching (S:=[[],g0]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,16,16,16,260]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g21 : Family := [[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w21 : Wins g21 := branching (S:=[g3,g20,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,12,12,0,12,265,524,780,1036,1292]) (by decide +kernel) (push w3 (push w20 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g22 : Family := [[4,8,12]]
theorem w22 : Wins g22 := branching (S:=[[]]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g23 : Family := [[4,8,12,16],[14,15,16]]
theorem w23 : Wins g23 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,0,16,16,270]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g24 : Family := [[4,8,12,16],[13,15,16]]
theorem w24 : Wins g24 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,16,0,16,269]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g25 : Family := [[4,8,12,16],[13,14,16]]
theorem w25 : Wins g25 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,16,16,0,269]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g26 : Family := [[4,8,12],[13,14,15]]
theorem w26 : Wins g26 := branching (S:=[g0,g22]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,270,269,269,0]) (by decide +kernel) (push w0 (push w22 emptyBook))
def g27 : Family := [[6,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w27 : Wins g27 := branching (S:=[g1,g18,g19,g21,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,1034,1290,1546,1802,2058]) (by decide +kernel) (push w1 (push w18 (push w19 (push w21 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g28 : Family := [[5,8],[13,14,15,16]]
theorem w28 : Wins g28 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,261,517,773,1029]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g29 : Family := [[5,7,8],[7,12],[4,8,12,16],[13,14,15,16]]
theorem w29 : Wins g29 := branching (S:=[g1,g18,g28,g19,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,7,263,0,524,775,0,0,0,1031,1287,1543,1799,2055]) (by decide +kernel) (push w1 (push w18 (push w28 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g30 : Family := [[5,6,8],[13,14,15,16]]
theorem w30 : Wins g30 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,261,517,773,1029]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g31 : Family := [[4,10,13],[13,14,15,16]]
theorem w31 : Wins g31 := branching (S:=[[],g5]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,260,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g32 : Family := [[4,13],[13,14,15,16]]
theorem w32 : Wins g32 := branching (S:=[[],g5]) (c:=[0,0,0,0,13,0,0,0,0,0,0,0,0,260,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g33 : Family := [[5,6,8]]
theorem w33 : Wins g33 := branching (S:=[[]]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g34 : Family := [[5,6,8],[14,15,16]]
theorem w34 : Wins g34 := branching (S:=[g5,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w33 emptyBook))
def g35 : Family := [[15,16]]
theorem w35 : Wins g35 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,15]) (by decide +kernel) (push noGoals emptyBook)
def g36 : Family := [[4,10,13],[13,15,16]]
theorem w36 : Wins g36 := branching (S:=[[],g35]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,260,0,13,13]) (by decide +kernel) (push noGoals (push w35 emptyBook))
def g37 : Family := [[14,16]]
theorem w37 : Wins g37 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,14]) (by decide +kernel) (push noGoals emptyBook)
def g38 : Family := [[4,10,13],[13,14,16]]
theorem w38 : Wins g38 := branching (S:=[[],g37]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,260,13,0,13]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g39 : Family := [[4,10,13],[13,14,15]]
theorem w39 : Wins g39 := branching (S:=[[],g10]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,260,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g40 : Family := [[5,6,8],[6,10],[4,10,13],[13,14,15,16]]
theorem w40 : Wins g40 := branching (S:=[g30,g31,g28,g32,g34,g36,g38,g39]) (c:=[0,0,0,0,10,262,522,0,262,0,774,0,0,1034,1286,1542,1798]) (by decide +kernel) (push w30 (push w31 (push w28 (push w32 (push w34 (push w36 (push w38 (push w39 emptyBook))))))))
def g41 : Family := [[9,11,12],[4,12,16],[13,14,15,16]]
theorem w41 : Wins g41 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g42 : Family := [[4,16],[13,14,15,16]]
theorem w42 : Wins g42 := branching (S:=[[],g0]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,0,16,16,16,260]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g43 : Family := [[4,12,16],[14,15,16]]
theorem w43 : Wins g43 := branching (S:=[[],g10]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,16,0,16,16,260]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g44 : Family := [[4,12,16],[13,15,16]]
theorem w44 : Wins g44 := branching (S:=[[],g12]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,16,16,0,16,260]) (by decide +kernel) (push noGoals (push w12 emptyBook))
def g45 : Family := [[4,12,16],[13,14,16]]
theorem w45 : Wins g45 := branching (S:=[[],g14]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,16,16,16,0,260]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g46 : Family := [[4,12],[13,14,15]]
theorem w46 : Wins g46 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,260,516,772,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g47 : Family := [[6,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w47 : Wins g47 := branching (S:=[g2,g19,g41,g42,g43,g44,g45,g46]) (c:=[0,0,0,0,10,0,266,0,0,266,518,266,778,1034,1290,1546,1802]) (by decide +kernel) (push w2 (push w19 (push w41 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g48 : Family := [[5,6,7,8]]
theorem w48 : Wins g48 := branching (S:=[[]]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g49 : Family := [[5,6,7,8],[13,14,15,16]]
theorem w49 : Wins g49 := branching (S:=[g3,g48]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,270,269,269,269]) (by decide +kernel) (push w3 (push w48 emptyBook))
def g50 : Family := [[5,6,7,8],[13,14,15]]
theorem w50 : Wins g50 := branching (S:=[g0,g48]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w48 emptyBook))
def g51 : Family := [[5,6,7,8],[7,12],[4,8,12,16],[13,14,15,16]]
theorem w51 : Wins g51 := branching (S:=[g49,g18,g30,g19,g20,g23,g24,g25,g50]) (c:=[0,0,0,0,12,263,263,524,775,0,0,0,1031,1287,1543,1799,2060]) (by decide +kernel) (push w49 (push w18 (push w30 (push w19 (push w20 (push w23 (push w24 (push w25 (push w50 emptyBook)))))))))
def g52 : Family := [[7,13],[13,14,15,16]]
theorem w52 : Wins g52 := branching (S:=[[],g5]) (c:=[0,0,0,0,0,0,0,13,0,0,0,0,0,263,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g53 : Family := [[4,7,13],[13,14,15,16]]
theorem w53 : Wins g53 := branching (S:=[[],g5]) (c:=[0,0,0,0,13,0,0,13,0,0,0,0,0,260,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g54 : Family := [[9,11],[13,14,15]]
theorem w54 : Wins g54 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,265,521,777,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g55 : Family := [[9,11],[4,8,16],[13,14,15,16]]
theorem w55 : Wins g55 := branching (S:=[g4,g20,g54]) (c:=[0,0,0,0,16,0,0,0,16,267,0,265,0,16,16,16,516]) (by decide +kernel) (push w4 (push w20 (push w54 emptyBook)))
def g56 : Family := [[9,11,12]]
theorem w56 : Wins g56 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g57 : Family := [[9,11,12],[4,8,12,16],[14,15,16]]
theorem w57 : Wins g57 := branching (S:=[g5,g4,g56,g10]) (c:=[0,0,0,0,12,0,0,0,12,12,0,12,272,0,528,528,780]) (by decide +kernel) (push w5 (push w4 (push w56 (push w10 emptyBook))))
def g58 : Family := [[4,7,13],[13,15,16]]
theorem w58 : Wins g58 := branching (S:=[[],g35]) (c:=[0,0,0,0,13,0,0,13,0,0,0,0,0,260,0,13,13]) (by decide +kernel) (push noGoals (push w35 emptyBook))
def g59 : Family := [[4,7,13],[13,14,16]]
theorem w59 : Wins g59 := branching (S:=[[],g37]) (c:=[0,0,0,0,13,0,0,13,0,0,0,0,0,260,13,0,13]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g60 : Family := [[4,7,13],[13,14,15]]
theorem w60 : Wins g60 := branching (S:=[[],g10]) (c:=[0,0,0,0,13,0,0,13,0,0,0,0,0,260,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g61 : Family := [[7,12],[9,11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w61 : Wins g61 := branching (S:=[g52,g32,g53,g55,g57,g58,g59,g60]) (c:=[0,0,0,0,12,0,0,268,524,524,0,524,775,1031,1292,1548,1804]) (by decide +kernel) (push w52 (push w32 (push w53 (push w55 (push w57 (push w58 (push w59 (push w60 emptyBook))))))))
def g62 : Family := [[4,8,16],[14,15,16]]
theorem w62 : Wins g62 := branching (S:=[[],g10]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,0,16,16,260]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g63 : Family := [[4,8,16],[13,15,16]]
theorem w63 : Wins g63 := branching (S:=[[],g12]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,16,0,16,260]) (by decide +kernel) (push noGoals (push w12 emptyBook))
def g64 : Family := [[4,8,16],[13,14,16]]
theorem w64 : Wins g64 := branching (S:=[[],g14]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,16,16,0,260]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g65 : Family := [[4,8],[13,14,15]]
theorem w65 : Wins g65 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,260,516,772,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g66 : Family := [[6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w66 : Wins g66 := branching (S:=[g9,g20,g42,g55,g62,g63,g64,g65]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,0,1034,1290,1546,1802]) (by decide +kernel) (push w9 (push w20 (push w42 (push w55 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g67 : Family := [[4,8,12,16],[15,16]]
theorem w67 : Wins g67 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,0,0,16,271]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g68 : Family := [[4,8,12,16],[14,16]]
theorem w68 : Wins g68 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,0,16,0,270]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g69 : Family := [[4,8,12],[14,15]]
theorem w69 : Wins g69 := branching (S:=[g10,g22]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,0,271,270,0]) (by decide +kernel) (push w10 (push w22 emptyBook))
def g70 : Family := [[6,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w70 : Wins g70 := branching (S:=[g11,g23,g43,g57,g62,g67,g68,g69]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,1034,0,1290,1546,1802]) (by decide +kernel) (push w11 (push w23 (push w43 (push w57 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g71 : Family := [[9,11,12],[4,8,12,16],[13,15,16]]
theorem w71 : Wins g71 := branching (S:=[g6,g4,g56,g12]) (c:=[0,0,0,0,12,0,0,0,12,12,0,12,272,528,0,528,780]) (by decide +kernel) (push w6 (push w4 (push w56 (push w12 emptyBook))))
def g72 : Family := [[4,8,12,16],[13,16]]
theorem w72 : Wins g72 := branching (S:=[[],g22]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,16,16,0,0,269]) (by decide +kernel) (push noGoals (push w22 emptyBook))
def g73 : Family := [[4,8,12],[13,15]]
theorem w73 : Wins g73 := branching (S:=[g12,g22]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,271,0,269,0]) (by decide +kernel) (push w12 (push w22 emptyBook))
def g74 : Family := [[6,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w74 : Wins g74 := branching (S:=[g13,g24,g44,g71,g63,g67,g72,g73]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,1034,1290,0,1546,1802]) (by decide +kernel) (push w13 (push w24 (push w44 (push w71 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g75 : Family := [[9,11,12],[4,8,12,16],[13,14,16]]
theorem w75 : Wins g75 := branching (S:=[g7,g4,g56,g14]) (c:=[0,0,0,0,12,0,0,0,12,12,0,12,272,528,528,0,780]) (by decide +kernel) (push w7 (push w4 (push w56 (push w14 emptyBook))))
def g76 : Family := [[4,8,12],[13,14]]
theorem w76 : Wins g76 := branching (S:=[g14,g22]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,270,269,0,0]) (by decide +kernel) (push w14 (push w22 emptyBook))
def g77 : Family := [[6,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w77 : Wins g77 := branching (S:=[g15,g25,g45,g75,g64,g68,g72,g76]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,1034,1290,1546,0,1802]) (by decide +kernel) (push w15 (push w25 (push w45 (push w75 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g78 : Family := [[4,7,10]]
theorem w78 : Wins g78 := branching (S:=[[]]) (c:=[0,0,0,0,7,0,0,4,0,0,4,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g79 : Family := [[4,7,10,13],[13,14,15]]
theorem w79 : Wins g79 := branching (S:=[[],g78]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,270,13,13,0]) (by decide +kernel) (push noGoals (push w78 emptyBook))
def g80 : Family := [[5,7,8]]
theorem w80 : Wins g80 := branching (S:=[[]]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g81 : Family := [[5,7,8],[13,14,15]]
theorem w81 : Wins g81 := branching (S:=[g0,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w80 emptyBook))
def g82 : Family := [[6,7,8]]
theorem w82 : Wins g82 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g83 : Family := [[5,6,7]]
theorem w83 : Wins g83 := branching (S:=[[]]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g84 : Family := [[5,6,7,8],[14,15]]
theorem w84 : Wins g84 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,14,270,526,782,0,0,0,0,0,1039,1038,0]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g85 : Family := [[4,7,10,13],[13,15]]
theorem w85 : Wins g85 := branching (S:=[[],g78]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,271,0,13,0]) (by decide +kernel) (push noGoals (push w78 emptyBook))
def g86 : Family := [[4,7,10,13],[13,14]]
theorem w86 : Wins g86 := branching (S:=[[],g78]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,270,13,0,0]) (by decide +kernel) (push noGoals (push w78 emptyBook))
def g87 : Family := [[5,6,7,8],[6,10],[4,7,10,13],[13,14,15]]
theorem w87 : Wins g87 := branching (S:=[g50,g79,g81,g39,g60,g84,g85,g86]) (c:=[0,0,0,0,10,262,522,774,262,0,1030,0,0,1290,1542,1798,0]) (by decide +kernel) (push w50 (push w79 (push w81 (push w39 (push w60 (push w84 (push w85 (push w86 emptyBook))))))))
def g88 : Family := [[5,6,7,8],[6,10],[7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w88 : Wins g88 := branching (S:=[g17,g27,g29,g40,g47,g51,g61,g66,g70,g74,g77,g87]) (c:=[0,0,0,0,7,263,522,780,1031,1290,1542,1290,1799,2055,2311,2567,2828]) (by decide +kernel) (push w17 (push w27 (push w29 (push w40 (push w47 (push w51 (push w61 (push w66 (push w70 (push w74 (push w77 (push w87 emptyBook))))))))))))
def g89 : Family := [[9,10,11,12]]
theorem w89 : Wins g89 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g90 : Family := [[9,10,11,12],[13,14,15,16]]
theorem w90 : Wins g90 := branching (S:=[g3,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,270,269,269,269]) (by decide +kernel) (push w3 (push w89 emptyBook))
def g91 : Family := [[11,15]]
theorem w91 : Wins g91 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,11,0]) (by decide +kernel) (push noGoals emptyBook)
def g92 : Family := [[4,10,13]]
theorem w92 : Wins g92 := branching (S:=[[]]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,4,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g93 : Family := [[4,10]]
theorem w93 : Wins g93 := branching (S:=[[]]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g94 : Family := [[4,10,13],[11,15],[13,14,15,16]]
theorem w94 : Wins g94 := branching (S:=[g91,g92,g93,g38]) (c:=[0,0,0,0,13,0,0,0,0,0,13,271,0,527,271,779,271]) (by decide +kernel) (push w91 (push w92 (push w93 (push w38 emptyBook))))
def g95 : Family := [[10,11,12],[13,14,15,16]]
theorem w95 : Wins g95 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,266,522,778,1034]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g96 : Family := [[9,11,12],[13,14,15,16]]
theorem w96 : Wins g96 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g97 : Family := [[9,10,12],[13,14,15,16]]
theorem w97 : Wins g97 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g98 : Family := [[9,10,11],[13,14,15,16]]
theorem w98 : Wins g98 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g99 : Family := [[9,10,11,12],[14,15,16]]
theorem w99 : Wins g99 := branching (S:=[g5,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,0,271,270,270]) (by decide +kernel) (push w5 (push w89 emptyBook))
def g100 : Family := [[9,10,11,12],[13,15,16]]
theorem w100 : Wins g100 := branching (S:=[g6,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,271,0,269,269]) (by decide +kernel) (push w6 (push w89 emptyBook))
def g101 : Family := [[9,10,11,12],[13,14,16]]
theorem w101 : Wins g101 := branching (S:=[g7,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,270,269,0,269]) (by decide +kernel) (push w7 (push w89 emptyBook))
def g102 : Family := [[9,10,11,12],[13,14,15]]
theorem w102 : Wins g102 := branching (S:=[g0,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,9,270,269,269,0]) (by decide +kernel) (push w0 (push w89 emptyBook))
def g103 : Family := [[7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w103 : Wins g103 := branching (S:=[g90,g94,g95,g96,g97,g98,g99,g100,g101,g102]) (c:=[0,0,0,0,7,0,0,268,0,519,775,1031,1287,1543,1799,2055,2311]) (by decide +kernel) (push w90 (push w94 (push w95 (push w96 (push w97 (push w98 (push w99 (push w100 (push w101 (push w102 emptyBook))))))))))
def g104 : Family := [[2,10],[13,14,15,16]]
theorem w104 : Wins g104 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,10,0,0,0,0,0,0,0,2,0,0,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g105 : Family := [[6,9],[2,6,10],[9,10,11,12],[13,14,15,16]]
theorem w105 : Wins g105 := branching (S:=[g90,g104,g95,g96,g97,g98,g99,g100,g101,g102]) (c:=[0,0,6,0,0,0,265,0,0,518,774,1030,1286,1542,1798,2054,2310]) (by decide +kernel) (push w90 (push w104 (push w95 (push w96 (push w97 (push w98 (push w99 (push w100 (push w101 (push w102 emptyBook))))))))))
def g106 : Family := [[11,15],[13,14,15,16]]
theorem w106 : Wins g106 := branching (S:=[[],g7]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,0,15,15,267,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g107 : Family := [[7,12],[7,11,15],[13,14,15,16]]
theorem w107 : Wins g107 := branching (S:=[g106,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,12,0,0,0,263,263,519,775,1031,1287]) (by decide +kernel) (push w106 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g108 : Family := [[4,7,13],[7,11,15],[13,14,15,16]]
theorem w108 : Wins g108 := branching (S:=[g3,g91,g5,g6,g7,g0]) (c:=[0,0,0,0,7,0,0,269,0,0,0,7,0,519,775,1031,1287]) (by decide +kernel) (push w3 (push w91 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g109 : Family := [[4,7,10,13]]
theorem w109 : Wins g109 := branching (S:=[[]]) (c:=[0,0,0,0,7,0,0,4,0,0,4,0,0,4,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g110 : Family := [[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w110 : Wins g110 := branching (S:=[g3,g92,g5,g109,g7]) (c:=[0,0,0,0,7,0,0,271,0,0,7,7,0,519,783,1031,783]) (by decide +kernel) (push w3 (push w92 (push w5 (push w109 (push w7 emptyBook)))))
def g111 : Family := [[2,10],[14,15,16]]
theorem w111 : Wins g111 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,10,0,0,0,0,0,0,0,2,0,0,0,258,514,770]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g112 : Family := [[13,16]]
theorem w112 : Wins g112 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,13]) (by decide +kernel) (push noGoals emptyBook)
def g113 : Family := [[4,7,10,13],[7,11,15],[13,15,16]]
theorem w113 : Wins g113 := branching (S:=[g6,g92,g109,g78,g112]) (c:=[0,0,0,0,7,0,0,271,0,0,7,527,0,783,0,1031,527]) (by decide +kernel) (push w6 (push w92 (push w109 (push w78 (push w112 emptyBook)))))
def g114 : Family := [[2,10],[13,14,16]]
theorem w114 : Wins g114 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,10,0,0,0,0,0,0,0,2,0,0,258,514,0,770]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g115 : Family := [[4,7,10,13],[7,11,15],[13,14,15]]
theorem w115 : Wins g115 := branching (S:=[g0,g92,g109,g78,g14]) (c:=[0,0,0,0,7,0,0,271,0,0,7,527,0,783,527,1031,0]) (by decide +kernel) (push w0 (push w92 (push w109 (push w78 (push w14 emptyBook)))))
def g116 : Family := [[2,10],[2,7,12],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w116 : Wins g116 := branching (S:=[g107,g104,g94,g108,g110,g111,g113,g114,g115]) (c:=[0,0,10,0,263,0,0,514,0,0,770,263,1026,1287,1538,1799,2050]) (by decide +kernel) (push w107 (push w104 (push w94 (push w108 (push w110 (push w111 (push w113 (push w114 (push w115 emptyBook)))))))))
def g117 : Family := [[10,13]]
theorem w117 : Wins g117 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,13,0,0,10,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g118 : Family := [[11,15],[14,15,16]]
theorem w118 : Wins g118 := branching (S:=[[],g37]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,0,0,15,267,15]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g119 : Family := [[10,13],[13,14,16]]
theorem w119 : Wins g119 := branching (S:=[[],g37]) (c:=[0,0,0,0,0,0,0,0,0,0,13,0,0,266,13,0,13]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g120 : Family := [[10,13],[11,15],[13,14,15,16]]
theorem w120 : Wins g120 := branching (S:=[g91,g117,g118,g119]) (c:=[0,0,0,0,0,0,0,0,0,0,13,271,0,522,13,779,13]) (by decide +kernel) (push w91 (push w117 (push w118 (push w119 emptyBook))))
def g121 : Family := [[4,13]]
theorem w121 : Wins g121 := branching (S:=[[]]) (c:=[0,0,0,0,13,0,0,0,0,0,0,0,0,4,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g122 : Family := [[10,12],[4,10,13]]
theorem w122 : Wins g122 := branching (S:=[[],g121]) (c:=[0,0,0,0,10,0,0,0,0,0,268,0,10,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g123 : Family := [[10,11,12],[4,10,13],[11,15],[13,14,15,16]]
theorem w123 : Wins g123 := branching (S:=[g106,g32,g122,g31,g118,g36,g38,g39]) (c:=[0,0,0,0,10,0,0,0,0,0,267,527,779,1034,1291,1547,1803]) (by decide +kernel) (push w106 (push w32 (push w122 (push w31 (push w118 (push w36 (push w38 (push w39 emptyBook))))))))
def g124 : Family := [[4,13],[13,14,16]]
theorem w124 : Wins g124 := branching (S:=[[],g37]) (c:=[0,0,0,0,13,0,0,0,0,0,0,0,0,260,13,0,13]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g125 : Family := [[4,13],[11,15],[13,14,15,16]]
theorem w125 : Wins g125 := branching (S:=[g91,g121,g118,g124]) (c:=[0,0,0,0,13,0,0,0,0,0,0,271,0,516,13,779,13]) (by decide +kernel) (push w91 (push w121 (push w118 (push w124 emptyBook))))
def g126 : Family := [[6,9],[9,10,12],[4,10,13]]
theorem w126 : Wins g126 := branching (S:=[g117,g92,g122,g121,g93]) (c:=[0,0,0,0,9,0,265,0,0,518,777,0,265,1033,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w122 (push w121 (push w93 emptyBook)))))
def g127 : Family := [[6,9]]
theorem w127 : Wins g127 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,9,0,0,6,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g128 : Family := [[11,12]]
theorem w128 : Wins g128 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g129 : Family := [[10,11,12],[4,10]]
theorem w129 : Wins g129 := branching (S:=[[],g128]) (c:=[0,0,0,0,10,0,0,0,0,0,260,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g130 : Family := [[6,9],[9,11,12]]
theorem w130 : Wins g130 := branching (S:=[[],g128]) (c:=[0,0,0,0,0,0,9,0,0,262,0,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g131 : Family := [[6,9],[9,10,11,12],[4,10]]
theorem w131 : Wins g131 := branching (S:=[g127,g93,g129,g130]) (c:=[0,0,0,0,10,0,265,0,0,518,772,265,265,0,0,0,0]) (by decide +kernel) (push w127 (push w93 (push w129 (push w130 emptyBook))))
def g132 : Family := [[10,11,12],[4,10,13]]
theorem w132 : Wins g132 := branching (S:=[[],g128]) (c:=[0,0,0,0,10,0,0,0,0,0,260,10,10,10,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g133 : Family := [[6,9],[9,10,11,12],[4,10,13]]
theorem w133 : Wins g133 := branching (S:=[g117,g92,g132,g121,g93]) (c:=[0,0,0,0,9,0,265,0,0,518,777,265,265,1033,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w132 (push w121 (push w93 emptyBook)))))
def g134 : Family := [[6,9],[14,16]]
theorem w134 : Wins g134 := branching (S:=[g37,g127]) (c:=[0,0,0,0,0,0,9,0,0,6,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w127 emptyBook))
def g135 : Family := [[6,9],[4,10,13],[13,14,16]]
theorem w135 : Wins g135 := branching (S:=[g127,g38,g134]) (c:=[0,0,0,0,13,0,265,0,0,262,13,0,0,516,13,0,13]) (by decide +kernel) (push w127 (push w38 (push w134 emptyBook)))
def g136 : Family := [[6,9],[9,10,11,12],[4,10,13],[11,15],[13,14,15,16]]
theorem w136 : Wins g136 := branching (S:=[g120,g94,g123,g125,g126,g131,g133,g135]) (c:=[0,0,0,0,9,0,265,0,0,518,777,1039,265,1295,1551,1803,1551]) (by decide +kernel) (push w120 (push w94 (push w123 (push w125 (push w126 (push w131 (push w133 (push w135 emptyBook))))))))
def g137 : Family := [[2,12]]
theorem w137 : Wins g137 := branching (S:=[[]]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g138 : Family := [[4,10],[14,15,16]]
theorem w138 : Wins g138 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,0,260,516,772]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g139 : Family := [[2,12],[4,10,13],[13,14,15,16]]
theorem w139 : Wins g139 := branching (S:=[g31,g137,g138]) (c:=[0,0,12,0,269,0,0,0,0,0,269,0,2,514,269,269,269]) (by decide +kernel) (push w31 (push w137 (push w138 emptyBook)))
def g140 : Family := [[11,12],[13,14,15,16]]
theorem w140 : Wins g140 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,267,523,779,1035]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g141 : Family := [[10,12],[13,14,15,16]]
theorem w141 : Wins g141 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,266,522,778,1034]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g142 : Family := [[10,11],[13,14,15,16]]
theorem w142 : Wins g142 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,266,522,778,1034]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g143 : Family := [[10,11,12]]
theorem w143 : Wins g143 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g144 : Family := [[10,11,12],[14,15,16]]
theorem w144 : Wins g144 := branching (S:=[g5,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,0,271,270,270]) (by decide +kernel) (push w5 (push w143 emptyBook))
def g145 : Family := [[10,11,12],[13,15,16]]
theorem w145 : Wins g145 := branching (S:=[g6,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,271,0,269,269]) (by decide +kernel) (push w6 (push w143 emptyBook))
def g146 : Family := [[10,11,12],[13,14,16]]
theorem w146 : Wins g146 := branching (S:=[g7,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,270,269,0,269]) (by decide +kernel) (push w7 (push w143 emptyBook))
def g147 : Family := [[10,11,12],[13,14,15]]
theorem w147 : Wins g147 := branching (S:=[g0,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,270,269,269,0]) (by decide +kernel) (push w0 (push w143 emptyBook))
def g148 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w148 : Wins g148 := branching (S:=[g95,g139,g140,g141,g142,g144,g145,g146,g147]) (c:=[0,0,7,0,7,0,0,267,0,0,519,775,1031,1287,1543,1799,2055]) (by decide +kernel) (push w95 (push w139 (push w140 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook)))))))))
def g149 : Family := [[2,12],[14,15,16]]
theorem w149 : Wins g149 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,0,258,514,770]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g150 : Family := [[2,12],[4,13],[13,14,15,16]]
theorem w150 : Wins g150 := branching (S:=[g32,g137,g149]) (c:=[0,0,12,0,269,0,0,0,0,0,0,0,2,516,269,269,269]) (by decide +kernel) (push w32 (push w137 (push w149 emptyBook)))
def g151 : Family := [[9,12],[13,14,15,16]]
theorem w151 : Wins g151 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g152 : Family := [[9,11],[13,14,15,16]]
theorem w152 : Wins g152 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g153 : Family := [[9,11,12],[14,15,16]]
theorem w153 : Wins g153 := branching (S:=[g5,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,0,271,270,270]) (by decide +kernel) (push w5 (push w56 emptyBook))
def g154 : Family := [[9,11,12],[13,15,16]]
theorem w154 : Wins g154 := branching (S:=[g6,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,271,0,269,269]) (by decide +kernel) (push w6 (push w56 emptyBook))
def g155 : Family := [[9,11,12],[13,14,16]]
theorem w155 : Wins g155 := branching (S:=[g7,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,270,269,0,269]) (by decide +kernel) (push w7 (push w56 emptyBook))
def g156 : Family := [[9,11,12],[13,14,15]]
theorem w156 : Wins g156 := branching (S:=[g0,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,270,269,269,0]) (by decide +kernel) (push w0 (push w56 emptyBook))
def g157 : Family := [[2,7,12],[9,11,12],[4,7,13],[7,11,15],[13,14,15,16]]
theorem w157 : Wins g157 := branching (S:=[g96,g150,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,7,0,7,0,0,267,0,519,0,775,1031,1287,1543,1799,2055]) (by decide +kernel) (push w96 (push w150 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook)))))))))
def g158 : Family := [[2,6,10],[13,14,15,16]]
theorem w158 : Wins g158 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g159 : Family := [[9,10,12]]
theorem w159 : Wins g159 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g160 : Family := [[9,10,12],[14,15,16]]
theorem w160 : Wins g160 := branching (S:=[g5,g159]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,0,271,270,270]) (by decide +kernel) (push w5 (push w159 emptyBook))
def g161 : Family := [[9,10,12],[13,15,16]]
theorem w161 : Wins g161 := branching (S:=[g6,g159]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,271,0,269,269]) (by decide +kernel) (push w6 (push w159 emptyBook))
def g162 : Family := [[9,10,12],[13,14,16]]
theorem w162 : Wins g162 := branching (S:=[g7,g159]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,270,269,0,269]) (by decide +kernel) (push w7 (push w159 emptyBook))
def g163 : Family := [[9,10,12],[13,14,15]]
theorem w163 : Wins g163 := branching (S:=[g0,g159]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,9,270,269,269,0]) (by decide +kernel) (push w0 (push w159 emptyBook))
def g164 : Family := [[6,9],[2,6,10],[9,10,12],[13,14,15,16]]
theorem w164 : Wins g164 := branching (S:=[g97,g104,g141,g151,g158,g160,g161,g162,g163]) (c:=[0,0,6,0,0,0,265,0,0,518,774,0,1033,1286,1542,1798,2054]) (by decide +kernel) (push w97 (push w104 (push w141 (push w151 (push w158 (push w160 (push w161 (push w162 (push w163 emptyBook)))))))))
def g165 : Family := [[9,10,11]]
theorem w165 : Wins g165 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g166 : Family := [[9,10,11],[14,15,16]]
theorem w166 : Wins g166 := branching (S:=[g5,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,0,271,270,270]) (by decide +kernel) (push w5 (push w165 emptyBook))
def g167 : Family := [[9,10,11],[13,15,16]]
theorem w167 : Wins g167 := branching (S:=[g6,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,271,0,269,269]) (by decide +kernel) (push w6 (push w165 emptyBook))
def g168 : Family := [[9,10,11],[13,14,16]]
theorem w168 : Wins g168 := branching (S:=[g7,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,270,269,0,269]) (by decide +kernel) (push w7 (push w165 emptyBook))
def g169 : Family := [[9,10,11],[13,14,15]]
theorem w169 : Wins g169 := branching (S:=[g0,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,270,269,269,0]) (by decide +kernel) (push w0 (push w165 emptyBook))
def g170 : Family := [[6,9],[2,6,10],[9,10,11],[13,14,15,16]]
theorem w170 : Wins g170 := branching (S:=[g98,g104,g142,g152,g158,g166,g167,g168,g169]) (c:=[0,0,6,0,0,0,265,0,0,518,774,1033,0,1286,1542,1798,2054]) (by decide +kernel) (push w98 (push w104 (push w142 (push w152 (push w158 (push w166 (push w167 (push w168 (push w169 emptyBook)))))))))
def g171 : Family := [[9,10,11,12],[15,16]]
theorem w171 : Wins g171 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,15,271,527,783,0,0,1040,1039]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g172 : Family := [[9,10,11,12],[14,16]]
theorem w172 : Wins g172 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,14,270,526,782,0,1040,0,1038]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g173 : Family := [[9,10,11,12],[14,15]]
theorem w173 : Wins g173 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,14,270,526,782,0,1039,1038,0]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g174 : Family := [[6,9],[2,6,10],[9,10,11,12],[14,15,16]]
theorem w174 : Wins g174 := branching (S:=[g99,g111,g144,g153,g160,g166,g171,g172,g173]) (c:=[0,0,6,0,0,0,265,0,0,518,774,1030,1286,0,1542,1798,2054]) (by decide +kernel) (push w99 (push w111 (push w144 (push w153 (push w160 (push w166 (push w171 (push w172 (push w173 emptyBook)))))))))
def g175 : Family := [[9,10,11],[4,10,13]]
theorem w175 : Wins g175 := branching (S:=[[],g4]) (c:=[0,0,0,0,10,0,0,0,0,10,260,10,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g176 : Family := [[2,12],[9,10,11,12],[4,10,13]]
theorem w176 : Wins g176 := branching (S:=[g92,g137,g121,g175]) (c:=[0,0,12,0,266,0,0,0,0,12,524,12,770,266,0,0,0]) (by decide +kernel) (push w92 (push w137 (push w121 (push w175 emptyBook))))
def g177 : Family := [[9,10,11,12],[13,16]]
theorem w177 : Wins g177 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,13,269,525,781,1040,0,0,1037]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g178 : Family := [[2,7,12],[9,10,11,12],[4,7,10,13]]
theorem w178 : Wins g178 := branching (S:=[g89,g92,g109,g56,g165]) (c:=[0,0,7,0,7,0,0,268,0,524,775,524,1031,7,0,0,0]) (by decide +kernel) (push w89 (push w92 (push w109 (push w56 (push w165 emptyBook)))))
def g179 : Family := [[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[13,15,16]]
theorem w179 : Wins g179 := branching (S:=[g100,g176,g145,g154,g161,g167,g171,g177,g178]) (c:=[0,0,7,0,7,0,0,271,0,519,775,1031,1287,1543,0,1799,2063]) (by decide +kernel) (push w100 (push w176 (push w145 (push w154 (push w161 (push w167 (push w171 (push w177 (push w178 emptyBook)))))))))
def g180 : Family := [[9,10,11,12],[13,14]]
theorem w180 : Wins g180 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,13,269,525,781,1038,1037,0,0]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g181 : Family := [[6,9],[2,6,10],[9,10,11,12],[13,14,16]]
theorem w181 : Wins g181 := branching (S:=[g101,g114,g146,g155,g162,g168,g172,g177,g180]) (c:=[0,0,6,0,0,0,265,0,0,518,774,1030,1286,1542,1798,0,2054]) (by decide +kernel) (push w101 (push w114 (push w146 (push w155 (push w162 (push w168 (push w172 (push w177 (push w180 emptyBook)))))))))
def g182 : Family := [[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w182 : Wins g182 := branching (S:=[g102,g176,g147,g156,g163,g169,g173,g178,g180]) (c:=[0,0,7,0,7,0,0,271,0,519,775,1031,1287,1543,1807,2055,0]) (by decide +kernel) (push w102 (push w176 (push w147 (push w156 (push w163 (push w169 (push w173 (push w178 (push w180 emptyBook)))))))))
def g183 : Family := [[6,9],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w183 : Wins g183 := branching (S:=[g103,g105,g116,g136,g148,g157,g164,g170,g174,g179,g181,g182]) (c:=[0,0,6,0,263,0,521,770,0,1030,1286,1543,1799,2055,2310,2567,2822]) (by decide +kernel) (push w103 (push w105 (push w116 (push w136 (push w148 (push w157 (push w164 (push w170 (push w174 (push w179 (push w181 (push w182 emptyBook))))))))))))
def g184 : Family := [[2,6],[13,14,15,16]]
theorem w184 : Wins g184 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g185 : Family := [[2,6,10],[9,10,11]]
theorem w185 : Wins g185 := branching (S:=[[],g4]) (c:=[0,0,10,0,0,0,10,0,0,10,258,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g186 : Family := [[2,6,10],[9,10,11,12]]
theorem w186 : Wins g186 := branching (S:=[[],g56]) (c:=[0,0,10,0,0,0,10,0,0,10,258,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g187 : Family := [[2,6,10]]
theorem w187 : Wins g187 := branching (S:=[[]]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g188 : Family := [[2,6,10],[13,14,15]]
theorem w188 : Wins g188 := branching (S:=[g0,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w187 emptyBook))
def g189 : Family := [[2,6,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w189 : Wins g189 := branching (S:=[g1,g158,g184,g185,g186,g188]) (c:=[0,0,10,0,0,0,10,0,268,10,524,10,784,1040,1040,1040,1292]) (by decide +kernel) (push w1 (push w158 (push w184 (push w185 (push w186 (push w188 emptyBook))))))
def g190 : Family := [[2,12],[13,14,15,16]]
theorem w190 : Wins g190 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g191 : Family := [[2,7,12]]
theorem w191 : Wins g191 := branching (S:=[[]]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g192 : Family := [[2,7,12],[13,14,15]]
theorem w192 : Wins g192 := branching (S:=[g0,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,270,269,269,0]) (by decide +kernel) (push w0 (push w191 emptyBook))
def g193 : Family := [[5,7,8],[2,7,12],[8,12,16],[13,14,15,16]]
theorem w193 : Wins g193 := branching (S:=[g1,g190,g2,g9,g11,g13,g15,g192]) (c:=[0,0,7,0,0,7,0,264,519,0,0,0,775,1031,1287,1543,1800]) (by decide +kernel) (push w1 (push w190 (push w2 (push w9 (push w11 (push w13 (push w15 (push w192 emptyBook))))))))
def g194 : Family := [[5,6],[13,14,15,16]]
theorem w194 : Wins g194 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,261,517,773,1029]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g195 : Family := [[5,6]]
theorem w195 : Wins g195 := branching (S:=[[]]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g196 : Family := [[5,6,8],[8,16],[13,14,15,16]]
theorem w196 : Wins g196 := branching (S:=[g3,g195,g5,g6,g7,g0]) (c:=[0,0,0,0,0,8,8,0,272,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w195 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g197 : Family := [[5,6,8],[13,15,16]]
theorem w197 : Wins g197 := branching (S:=[g6,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w33 emptyBook))
def g198 : Family := [[5,6,8],[13,14,16]]
theorem w198 : Wins g198 := branching (S:=[g7,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w33 emptyBook))
def g199 : Family := [[5,6,8],[13,14,15]]
theorem w199 : Wins g199 := branching (S:=[g0,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w33 emptyBook))
end StripBook.Higher.Jagged.Sharp
