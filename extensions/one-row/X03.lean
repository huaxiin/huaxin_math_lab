import X02
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g600 : Family := [[4,10,13],[4,12,16],[13,14,16]]
theorem w600 : Wins g600 := branching (S:=[g564,g7,g37,g599,g14]) (c:=[0,0,0,0,13,0,0,0,0,0,260,0,260,516,781,0,1028]) (by decide +kernel) (push w564 (push w7 (push w37 (push w599 (push w14 emptyBook)))))
def g601 : Family := [[11,15],[13,14,15]]
theorem w601 : Wins g601 := branching (S:=[[],g14]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,0,15,15,267,0]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g602 : Family := [[4,10,13],[11,15],[4,12,16],[13,14,15,16]]
theorem w602 : Wins g602 := branching (S:=[g598,g106,g587,g118,g600,g601]) (c:=[0,0,0,0,13,0,0,0,0,0,260,527,260,772,527,1035,1284]) (by decide +kernel) (push w598 (push w106 (push w587 (push w118 (push w600 (push w601 emptyBook))))))
def g603 : Family := [[6,8],[13,14,15,16]]
theorem w603 : Wins g603 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,262,518,774,1030]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g604 : Family := [[5,6,8],[4,8,12,16]]
theorem w604 : Wins g604 := branching (S:=[[],g599]) (c:=[0,0,0,0,8,8,8,0,261,0,0,0,8,0,0,0,8]) (by decide +kernel) (push noGoals (push w599 emptyBook))
def g605 : Family := [[5,6,8],[4,13],[4,8,12,16],[13,14,15,16]]
theorem w605 : Wins g605 := branching (S:=[g566,g603,g28,g194,g30,g34,g604,g199]) (c:=[0,0,0,0,13,260,516,0,772,0,0,0,1028,1284,1549,1549,1796]) (by decide +kernel) (push w566 (push w603 (push w28 (push w194 (push w30 (push w34 (push w604 (push w199 emptyBook))))))))
def g606 : Family := [[10,13],[8,12,16]]
theorem w606 : Wins g606 := branching (S:=[g564,g585,g117]) (c:=[0,0,0,0,0,0,0,0,10,0,269,0,520,266,0,0,520]) (by decide +kernel) (push w564 (push w585 (push w117 emptyBook)))
def g607 : Family := [[5,8],[4,10,13]]
theorem w607 : Wins g607 := branching (S:=[g117,g92,g262]) (c:=[0,0,0,0,5,264,0,0,261,0,516,0,0,516,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w262 emptyBook)))
def g608 : Family := [[4,13],[4,8,12,16]]
theorem w608 : Wins g608 := branching (S:=[g585,[]]) (c:=[0,0,0,0,13,0,0,0,260,0,0,0,260,260,0,0,260]) (by decide +kernel) (push w585 (push noGoals emptyBook))
def g609 : Family := [[5,6,8],[4,10,13],[6,16],[4,8,12,16]]
theorem w609 : Wins g609 := branching (S:=[g606,g588,g607,g587,g608,g589,g590,g593]) (c:=[0,0,0,0,6,262,528,0,774,0,1030,0,1286,1542,0,0,1798]) (by decide +kernel) (push w606 (push w588 (push w607 (push w587 (push w608 (push w589 (push w590 (push w593 emptyBook))))))))
def g610 : Family := [[5,6,8],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w610 : Wins g610 := branching (S:=[g202,g31,g194,g30,g34,g197,g198,g199]) (c:=[0,0,0,0,8,264,264,0,516,0,772,0,0,1028,1284,1540,1796]) (by decide +kernel) (push w202 (push w31 (push w194 (push w30 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g611 : Family := [[6,8],[14,15,16]]
theorem w611 : Wins g611 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,0,262,518,774]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g612 : Family := [[5,6,8],[4,10],[4,8,12,16],[14,15,16]]
theorem w612 : Wins g612 := branching (S:=[g567,g611,g596,g315,g34,g317,g318,g319]) (c:=[0,0,0,0,10,260,516,0,772,0,1028,0,1028,0,1284,1540,1796]) (by decide +kernel) (push w567 (push w611 (push w596 (push w315 (push w34 (push w317 (push w318 (push w319 emptyBook))))))))
def g613 : Family := [[5,6],[13,15,16]]
theorem w613 : Wins g613 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,261,0,517,773]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g614 : Family := [[5,6,8],[4,8,12]]
theorem w614 : Wins g614 := branching (S:=[[],g195]) (c:=[0,0,0,0,8,8,8,0,260,0,0,0,8,0,0,0,0]) (by decide +kernel) (push noGoals (push w195 emptyBook))
def g615 : Family := [[5,6,8],[4,10,13],[4,8,12,16],[13,15,16]]
theorem w615 : Wins g615 := branching (S:=[g566,g36,g613,g604,g197,g317,g614]) (c:=[0,0,0,0,13,264,264,0,516,0,781,0,1028,1284,0,781,1549]) (by decide +kernel) (push w566 (push w36 (push w613 (push w604 (push w197 (push w317 (push w614 emptyBook)))))))
def g616 : Family := [[5,6],[13,14,16]]
theorem w616 : Wins g616 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,261,517,0,773]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g617 : Family := [[5,6,8],[4,10,13],[4,8,12,16],[13,14,16]]
theorem w617 : Wins g617 := branching (S:=[g566,g38,g616,g604,g198,g318,g614]) (c:=[0,0,0,0,13,264,264,0,516,0,781,0,1028,1284,781,0,1549]) (by decide +kernel) (push w566 (push w38 (push w616 (push w604 (push w198 (push w318 (push w614 emptyBook)))))))
def g618 : Family := [[5,6],[13,14,15]]
theorem w618 : Wins g618 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,261,517,773,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g619 : Family := [[5,6,8],[4,10,13],[4,8,12],[13,14,15]]
theorem w619 : Wins g619 := branching (S:=[g568,g39,g618,g199,g319,g614]) (c:=[0,0,0,0,8,264,264,0,516,0,772,0,772,1028,1293,1293,0]) (by decide +kernel) (push w568 (push w39 (push w618 (push w199 (push w319 (push w614 emptyBook))))))
def g620 : Family := [[5,6,8],[4,10,13],[11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w620 : Wins g620 := branching (S:=[g569,g594,g597,g602,g605,g609,g610,g612,g615,g617,g619]) (c:=[0,0,0,0,11,262,523,0,774,0,1035,1295,1547,1803,2059,2315,2571]) (by decide +kernel) (push w569 (push w594 (push w597 (push w602 (push w605 (push w609 (push w610 (push w612 (push w615 (push w617 (push w619 emptyBook)))))))))))
def g621 : Family := [[6,11,16],[12,16],[13,14,15,16]]
theorem w621 : Wins g621 := branching (S:=[[],g456]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,16,16,16,16,268]) (by decide +kernel) (push noGoals (push w456 emptyBook))
def g622 : Family := [[2,4],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w622 : Wins g622 := branching (S:=[g555,g621,g580,g456]) (c:=[0,0,4,0,258,0,528,0,0,0,0,528,4,528,528,528,772]) (by decide +kernel) (push w555 (push w621 (push w580 (push w456 emptyBook))))
def g623 : Family := [[2,4],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w623 : Wins g623 := branching (S:=[g515,g571,g580,g583]) (c:=[0,0,4,0,258,0,528,0,528,0,0,0,528,528,528,528,774]) (by decide +kernel) (push w515 (push w571 (push w580 (push w583 emptyBook))))
def g624 : Family := [[6,11,16],[8,16],[13,14,15,16]]
theorem w624 : Wins g624 := branching (S:=[[],g456]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,0,16,16,16,264]) (by decide +kernel) (push noGoals (push w456 emptyBook))
def g625 : Family := [[2,4],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w625 : Wins g625 := branching (S:=[g555,g624,g580,g456]) (c:=[0,0,4,0,258,0,528,0,4,0,0,528,0,528,528,528,772]) (by decide +kernel) (push w555 (push w624 (push w580 (push w456 emptyBook))))
def g626 : Family := [[2,4],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w626 : Wins g626 := branching (S:=[g483,g574,g580,g489]) (c:=[0,0,4,0,258,0,528,0,528,0,0,528,528,0,528,528,772]) (by decide +kernel) (push w483 (push w574 (push w580 (push w489 emptyBook))))
def g627 : Family := [[6,11,16],[8,12,16],[13,15,16]]
theorem w627 : Wins g627 := branching (S:=[[],g459]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,16,16,0,16,262]) (by decide +kernel) (push noGoals (push w459 emptyBook))
def g628 : Family := [[2,4],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w628 : Wins g628 := branching (S:=[g559,g627,g580,g496]) (c:=[0,0,4,0,258,0,528,0,528,0,0,528,528,528,0,528,772]) (by decide +kernel) (push w559 (push w627 (push w580 (push w496 emptyBook))))
def g629 : Family := [[2,4],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w629 : Wins g629 := branching (S:=[g560,g575,g580,g497]) (c:=[0,0,4,0,258,0,528,0,528,0,0,528,528,528,528,0,772]) (by decide +kernel) (push w560 (push w575 (push w580 (push w497 emptyBook))))
def g630 : Family := [[5,7,8],[2,7,12],[13,14,15]]
theorem w630 : Wins g630 := branching (S:=[g0,g327,g10,g12,g14]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,7,519,775,1031,0]) (by decide +kernel) (push w0 (push w327 (push w10 (push w12 (push w14 emptyBook)))))
def g631 : Family := [[6,8],[13,14,15]]
theorem w631 : Wins g631 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,262,518,774,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g632 : Family := [[5,6,8],[13,15]]
theorem w632 : Wins g632 := branching (S:=[g12,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w33 emptyBook))
def g633 : Family := [[5,6,8],[13,14]]
theorem w633 : Wins g633 := branching (S:=[g14,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w33 emptyBook))
def g634 : Family := [[5,6,8],[2,12],[13,14,15]]
theorem w634 : Wins g634 := branching (S:=[g199,g631,g327,g618,g319,g632,g633]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,1026,1282,1538,0]) (by decide +kernel) (push w199 (push w631 (push w327 (push w618 (push w319 (push w632 (push w633 emptyBook)))))))
def g635 : Family := [[2,7,12],[7,15],[13,14,15]]
theorem w635 : Wins g635 := branching (S:=[g0,g137,g191,g14]) (c:=[0,0,7,0,0,0,0,271,0,0,0,0,7,527,527,775,0]) (by decide +kernel) (push w0 (push w137 (push w191 (push w14 emptyBook))))
def g636 : Family := [[5,6,7,8],[2,7,12],[14,15]]
theorem w636 : Wins g636 := branching (S:=[g10,g319,g350]) (c:=[0,0,7,0,0,7,7,258,7,0,0,0,7,0,527,526,0]) (by decide +kernel) (push w10 (push w319 (push w350 emptyBook)))
def g637 : Family := [[5,6,7,8],[2,7,12],[13,15]]
theorem w637 : Wins g637 := branching (S:=[g12,g632,g350]) (c:=[0,0,7,0,0,7,7,258,7,0,0,0,7,527,0,525,0]) (by decide +kernel) (push w12 (push w632 (push w350 emptyBook)))
def g638 : Family := [[5,6,7,8],[2,7,12],[13,14]]
theorem w638 : Wins g638 := branching (S:=[g14,g633,g350]) (c:=[0,0,7,0,0,7,7,258,7,0,0,0,7,526,525,0,0]) (by decide +kernel) (push w14 (push w633 (push w350 emptyBook)))
def g639 : Family := [[5,6,7,8],[2,7,12],[7,11,15],[6,11],[13,14,15]]
theorem w639 : Wins g639 := branching (S:=[g456,g630,g634,g635,g636,g637,g638]) (c:=[0,0,7,0,0,7,267,523,7,0,0,774,7,1035,1291,1547,0]) (by decide +kernel) (push w456 (push w630 (push w634 (push w635 (push w636 (push w637 (push w638 emptyBook)))))))
def g640 : Family := [[2,4],[5,6,7,8],[2,7,12],[4,7,10,13],[7,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w640 : Wins g640 := branching (S:=[g561,g579,g581,g584,g620,g622,g623,g625,g626,g628,g629,g639]) (c:=[0,0,4,0,258,519,775,1026,1287,0,519,1543,1799,2055,2311,2567,2820]) (by decide +kernel) (push w561 (push w579 (push w581 (push w584 (push w620 (push w622 (push w623 (push w625 (push w626 (push w628 (push w629 (push w639 emptyBook))))))))))))
def g641 : Family := [[8,16]]
theorem w641 : Wins g641 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,8]) (by decide +kernel) (push noGoals emptyBook)
def g642 : Family := [[2,12],[8,12,16]]
theorem w642 : Wins g642 := branching (S:=[[],g641]) (c:=[0,0,12,0,0,0,0,0,12,0,0,0,258,0,0,0,12]) (by decide +kernel) (push noGoals (push w641 emptyBook))
def g643 : Family := [[8,16],[14,15,16]]
theorem w643 : Wins g643 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,0,0,16,16,264]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g644 : Family := [[10,13],[8,16],[13,14,15,16]]
theorem w644 : Wins g644 := branching (S:=[g117,g641,g643,g568]) (c:=[0,0,0,0,0,0,0,0,16,0,269,0,0,522,269,269,776]) (by decide +kernel) (push w117 (push w641 (push w643 (push w568 emptyBook))))
def g645 : Family := [[2,12],[8,12,16],[14,15,16]]
theorem w645 : Wins g645 := branching (S:=[g5,g643,g35,g37,g10]) (c:=[0,0,12,0,0,0,0,0,12,0,0,0,258,0,524,780,1036]) (by decide +kernel) (push w5 (push w643 (push w35 (push w37 (push w10 emptyBook)))))
def g646 : Family := [[10,13],[13,15,16]]
theorem w646 : Wins g646 := branching (S:=[[],g35]) (c:=[0,0,0,0,0,0,0,0,0,0,13,0,0,266,0,13,13]) (by decide +kernel) (push noGoals (push w35 emptyBook))
def g647 : Family := [[2,12],[10,13],[8,12,16],[13,14,15,16]]
theorem w647 : Wins g647 := branching (S:=[g202,g642,g644,g645,g646,g119,g568]) (c:=[0,0,12,0,0,0,0,0,12,0,269,0,514,778,1036,1292,1548]) (by decide +kernel) (push w202 (push w642 (push w644 (push w645 (push w646 (push w119 (push w568 emptyBook)))))))
def g648 : Family := [[6,8],[10,13]]
theorem w648 : Wins g648 := branching (S:=[g117,g523]) (c:=[0,0,0,0,0,0,8,0,6,0,269,0,0,266,0,0,0]) (by decide +kernel) (push w117 (push w523 emptyBook))
def g649 : Family := [[6,7,8],[2,7,12],[7,10,13]]
theorem w649 : Wins g649 := branching (S:=[[],g648]) (c:=[0,0,7,0,0,0,7,258,7,0,7,0,7,7,0,0,0]) (by decide +kernel) (push noGoals (push w648 emptyBook))
def g650 : Family := [[6,7,8],[2,7,12],[7,10,13],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w650 : Wins g650 := branching (S:=[g449,g582,g647,g621,g649,g624,g574,g627,g575,g461]) (c:=[0,0,7,0,0,0,263,518,775,0,7,1040,1287,1543,1799,2055,2311]) (by decide +kernel) (push w449 (push w582 (push w647 (push w621 (push w649 (push w624 (push w574 (push w627 (push w575 (push w461 emptyBook))))))))))
def g651 : Family := [[2,12],[10,13]]
theorem w651 : Wins g651 := branching (S:=[g117,g137]) (c:=[0,0,12,0,0,0,0,0,0,0,269,0,2,266,0,0,0]) (by decide +kernel) (push w117 (push w137 emptyBook))
def g652 : Family := [[7,8],[2,7,12],[7,10,13]]
theorem w652 : Wins g652 := branching (S:=[[],g651]) (c:=[0,0,7,0,0,0,0,264,7,0,7,0,7,7,0,0,0]) (by decide +kernel) (push noGoals (push w651 emptyBook))
def g653 : Family := [[2,12],[9,11,12]]
theorem w653 : Wins g653 := branching (S:=[[],g4]) (c:=[0,0,12,0,0,0,0,0,0,12,0,12,258,0,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g654 : Family := [[9,10,11],[10,13]]
theorem w654 : Wins g654 := branching (S:=[[],g4]) (c:=[0,0,0,0,0,0,0,0,0,10,269,10,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g655 : Family := [[2,12],[9,10,11,12],[10,13]]
theorem w655 : Wins g655 := branching (S:=[g117,g137,g653,g654]) (c:=[0,0,12,0,0,0,0,0,0,266,525,266,770,266,0,0,0]) (by decide +kernel) (push w117 (push w137 (push w653 (push w654 emptyBook))))
def g656 : Family := [[2,7,12],[10,11,12],[7,10,13]]
theorem w656 : Wins g656 := branching (S:=[g143,g137,g128,g191,g452]) (c:=[0,0,7,0,0,0,0,266,0,0,519,778,1031,7,0,0,0]) (by decide +kernel) (push w143 (push w137 (push w128 (push w191 (push w452 emptyBook)))))
def g657 : Family := [[5,7,8],[5,9],[2,7,12],[9,10,11,12],[7,10,13]]
theorem w657 : Wins g657 := branching (S:=[g450,g652,g655,g656,g477,g454,g455]) (c:=[0,0,7,0,0,265,0,517,7,773,1031,1287,1543,7,0,0,0]) (by decide +kernel) (push w450 (push w652 (push w655 (push w656 (push w477 (push w454 (push w455 emptyBook)))))))
def g658 : Family := [[11,16],[14,15,16]]
theorem w658 : Wins g658 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,0,0,0,0,16,0,0,16,16,267]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g659 : Family := [[10,13],[11,16],[13,14,15,16]]
theorem w659 : Wins g659 := branching (S:=[g464,g117,g658,g568]) (c:=[0,0,0,0,0,0,0,0,0,0,13,272,0,522,13,13,779]) (by decide +kernel) (push w464 (push w117 (push w658 (push w568 emptyBook))))
def g660 : Family := [[6,8],[6,11,16]]
theorem w660 : Wins g660 := branching (S:=[g464,[]]) (c:=[0,0,0,0,0,0,8,0,262,0,0,262,0,0,0,0,262]) (by decide +kernel) (push w464 (push noGoals emptyBook))
def g661 : Family := [[6,8],[6,11,16],[14,15,16]]
theorem w661 : Wins g661 := branching (S:=[g658,g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,8,0,262,0,0,262,0,0,518,774,1030]) (by decide +kernel) (push w658 (push w5 (push w35 (push w37 (push w10 emptyBook)))))
def g662 : Family := [[6,8],[10,13],[6,11,16],[13,14,15,16]]
theorem w662 : Wins g662 := branching (S:=[g659,g202,g660,g661,g646,g119,g568]) (c:=[0,0,0,0,0,0,8,0,262,0,525,262,0,778,1030,1286,1542]) (by decide +kernel) (push w659 (push w202 (push w660 (push w661 (push w646 (push w119 (push w568 emptyBook)))))))
def g663 : Family := [[5,6,8],[5,9],[6,11,16]]
theorem w663 : Wins g663 := branching (S:=[g660,g464,g481,g482,g484]) (c:=[0,0,0,0,0,9,261,0,517,517,0,773,0,0,0,0,1029]) (by decide +kernel) (push w660 (push w464 (push w481 (push w482 (push w484 emptyBook)))))
def g664 : Family := [[6,16],[14,15,16]]
theorem w664 : Wins g664 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,16,262]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g665 : Family := [[10,13],[6,16],[13,14,15,16]]
theorem w665 : Wins g665 := branching (S:=[g117,g482,g664,g568]) (c:=[0,0,0,0,0,0,16,0,0,0,269,0,0,522,269,269,774]) (by decide +kernel) (push w117 (push w482 (push w664 (push w568 emptyBook))))
def g666 : Family := [[6,11,16],[15,16]]
theorem w666 : Wins g666 := branching (S:=[[],g484]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,0,0,16,271]) (by decide +kernel) (push noGoals (push w484 emptyBook))
def g667 : Family := [[6,11,16],[14,16]]
theorem w667 : Wins g667 := branching (S:=[[],g484]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,0,16,0,270]) (by decide +kernel) (push noGoals (push w484 emptyBook))
def g668 : Family := [[5,6,8],[5,9],[6,11,16],[14,15,16]]
theorem w668 : Wins g668 := branching (S:=[g661,g658,g483,g664,g666,g667,g489]) (c:=[0,0,0,0,0,9,261,0,517,517,0,773,0,0,1029,1285,1541]) (by decide +kernel) (push w661 (push w658 (push w483 (push w664 (push w666 (push w667 (push w489 emptyBook)))))))
def g669 : Family := [[10,13],[6,11,16],[13,15,16]]
theorem w669 : Wins g669 := branching (S:=[g464,g481,g482,g666,g484]) (c:=[0,0,0,0,0,0,13,0,0,0,269,525,0,778,0,269,1037]) (by decide +kernel) (push w464 (push w481 (push w482 (push w666 (push w484 emptyBook)))))
def g670 : Family := [[10,13],[6,11,16],[13,14,16]]
theorem w670 : Wins g670 := branching (S:=[g464,g481,g482,g667,g484]) (c:=[0,0,0,0,0,0,13,0,0,0,269,525,0,778,269,0,1037]) (by decide +kernel) (push w464 (push w481 (push w482 (push w667 (push w484 emptyBook)))))
def g671 : Family := [[10,13],[6,11],[13,14,15]]
theorem w671 : Wins g671 := branching (S:=[g568,g484,g489]) (c:=[0,0,0,0,0,0,11,0,0,0,269,6,0,522,269,269,0]) (by decide +kernel) (push w568 (push w484 (push w489 emptyBook)))
def g672 : Family := [[5,6,8],[5,9],[10,13],[6,11,16],[13,14,15,16]]
theorem w672 : Wins g672 := branching (S:=[g662,g659,g485,g663,g665,g668,g669,g670,g671]) (c:=[0,0,0,0,0,9,261,0,517,517,781,1029,0,1290,1541,1797,2053]) (by decide +kernel) (push w662 (push w659 (push w485 (push w663 (push w665 (push w668 (push w669 (push w670 (push w671 emptyBook)))))))))
def g673 : Family := [[6,7],[7,10,13],[6,11,16],[13,14,15,16]]
theorem w673 : Wins g673 := branching (S:=[g556,g202,g555,g201,g483,g204,g205,g206]) (c:=[0,0,0,0,0,0,7,262,0,0,519,774,0,1031,1286,1542,1798]) (by decide +kernel) (push w556 (push w202 (push w555 (push w201 (push w483 (push w204 (push w205 (push w206 emptyBook))))))))
def g674 : Family := [[7,10,13],[11,16],[13,14,15,16]]
theorem w674 : Wins g674 := branching (S:=[g464,g500,g501,g206]) (c:=[0,0,0,0,0,0,0,13,0,0,13,272,0,528,272,272,779]) (by decide +kernel) (push w464 (push w500 (push w501 (push w206 emptyBook))))
def g675 : Family := [[7,13],[6,11,16],[13,14,15,16]]
theorem w675 : Wins g675 := branching (S:=[g464,g481,g482,g483,g484]) (c:=[0,0,0,0,0,0,13,269,0,0,0,525,0,775,269,269,1037]) (by decide +kernel) (push w464 (push w481 (push w482 (push w483 (push w484 emptyBook)))))
def g676 : Family := [[7,10],[6,11,16],[14,15,16]]
theorem w676 : Wins g676 := branching (S:=[g501,g483,g543]) (c:=[0,0,0,0,0,0,16,266,0,0,263,16,0,0,16,16,518]) (by decide +kernel) (push w501 (push w483 (push w543 emptyBook)))
def g677 : Family := [[7,10,13],[6,11,16],[13,15,16]]
theorem w677 : Wins g677 := branching (S:=[g500,g481,g501,g484]) (c:=[0,0,0,0,0,0,16,269,0,0,269,16,0,528,0,269,781]) (by decide +kernel) (push w500 (push w481 (push w501 (push w484 emptyBook))))
def g678 : Family := [[7,10,13],[6,11,16],[13,14,16]]
theorem w678 : Wins g678 := branching (S:=[g500,g481,g501,g484]) (c:=[0,0,0,0,0,0,16,269,0,0,269,16,0,528,269,0,781]) (by decide +kernel) (push w500 (push w481 (push w501 (push w484 emptyBook))))
def g679 : Family := [[5,6,7],[5,9],[7,10,13],[6,11,16],[13,14,15,16]]
theorem w679 : Wins g679 := branching (S:=[g673,g674,g485,g502,g675,g518,g676,g677,g678,g544]) (c:=[0,0,0,0,0,9,261,517,0,773,1029,1285,0,1541,1797,2053,2309]) (by decide +kernel) (push w673 (push w674 (push w485 (push w502 (push w675 (push w518 (push w676 (push w677 (push w678 (push w544 emptyBook))))))))))
def g680 : Family := [[2,7]]
theorem w680 : Wins g680 := branching (S:=[[]]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g681 : Family := [[2,7],[13,14,15]]
theorem w681 : Wins g681 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,258,514,770,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g682 : Family := [[2,7],[6,11],[13,14,15]]
theorem w682 : Wins g682 := branching (S:=[g456,g681,g489,g496,g497]) (c:=[0,0,7,0,0,0,267,2,0,0,0,262,0,514,770,1026,0]) (by decide +kernel) (push w456 (push w681 (push w489 (push w496 (push w497 emptyBook)))))
def g683 : Family := [[2,7],[6,11,16],[8,16],[13,14,15,16]]
theorem w683 : Wins g683 := branching (S:=[g624,g680,g682]) (c:=[0,0,7,0,0,0,272,2,272,0,0,272,0,272,272,272,520]) (by decide +kernel) (push w624 (push w680 (push w682 emptyBook)))
def g684 : Family := [[2,7,12],[10,11,12],[7,10,13],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w684 : Wins g684 := branching (S:=[g502,g656,g485,g675,g518,g683,g676,g677,g678,g544]) (c:=[0,0,12,0,0,0,272,524,12,0,780,1036,1290,1548,1804,2060,2316]) (by decide +kernel) (push w502 (push w656 (push w485 (push w675 (push w518 (push w683 (push w676 (push w677 (push w678 (push w544 emptyBook))))))))))
def g685 : Family := [[11,12],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w685 : Wins g685 := branching (S:=[g1,g555,g515,g9,g128,g16]) (c:=[0,0,0,0,0,0,11,0,268,0,0,524,779,1040,1040,1040,1291]) (by decide +kernel) (push w1 (push w555 (push w515 (push w9 (push w128 (push w16 emptyBook))))))
def g686 : Family := [[5,9],[9,11,12],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w686 : Wins g686 := branching (S:=[g449,g477,g685,g571,g624,g461]) (c:=[0,0,0,0,0,9,272,0,272,517,0,777,1033,272,272,272,1289]) (by decide +kernel) (push w449 (push w477 (push w685 (push w571 (push w624 (push w461 emptyBook))))))
def g687 : Family := [[5,6,8],[10,13]]
theorem w687 : Wins g687 := branching (S:=[g117,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,269,0,0,266,0,0,0]) (by decide +kernel) (push w117 (push w33 emptyBook))
def g688 : Family := [[5,8],[10,13]]
theorem w688 : Wins g688 := branching (S:=[g117,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,269,0,0,266,0,0,0]) (by decide +kernel) (push w117 (push w262 emptyBook))
def g689 : Family := [[5,6],[10,13]]
theorem w689 : Wins g689 := branching (S:=[g117,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,269,0,0,266,0,0,0]) (by decide +kernel) (push w117 (push w195 emptyBook))
def g690 : Family := [[5,6,8],[2,12]]
theorem w690 : Wins g690 := branching (S:=[g33,g523,g262,g195]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,0,0,0,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 emptyBook))))
def g691 : Family := [[5,6,8],[2,12],[10,13]]
theorem w691 : Wins g691 := branching (S:=[g687,g648,g688,g689,g690]) (c:=[0,0,12,0,0,258,514,0,770,0,1037,0,2,1034,0,0,0]) (by decide +kernel) (push w687 (push w648 (push w688 (push w689 (push w690 emptyBook)))))
def g692 : Family := [[7,13]]
theorem w692 : Wins g692 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,13,0,0,0,0,0,7,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g693 : Family := [[2,7,12],[10,12],[7,10,13]]
theorem w693 : Wins g693 := branching (S:=[g500,g137,g692,g680,g191]) (c:=[0,0,12,0,0,0,0,266,0,0,524,0,778,1034,0,0,0]) (by decide +kernel) (push w500 (push w137 (push w692 (push w680 (push w191 emptyBook)))))
def g694 : Family := [[5,6,7,8],[2,7,12],[7,13]]
theorem w694 : Wins g694 := branching (S:=[[],g690]) (c:=[0,0,7,0,0,7,7,269,7,0,0,0,7,7,0,0,0]) (by decide +kernel) (push noGoals (push w690 emptyBook))
def g695 : Family := [[5,6,7,8],[2,7],[7,10,13]]
theorem w695 : Wins g695 := branching (S:=[[],g687]) (c:=[0,0,7,0,0,7,7,258,7,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w687 emptyBook))
def g696 : Family := [[5,6,7,8],[5,9],[2,7,12],[9,10,12],[7,10,13]]
theorem w696 : Wins g696 := branching (S:=[g454,g649,g691,g693,g694,g695]) (c:=[0,0,7,0,0,265,7,521,7,773,1033,0,1289,7,0,0,0]) (by decide +kernel) (push w454 (push w649 (push w691 (push w693 (push w694 (push w695 emptyBook))))))
def g697 : Family := [[5,7,8],[2,7],[7,10,13]]
theorem w697 : Wins g697 := branching (S:=[[],g688]) (c:=[0,0,7,0,0,7,0,258,7,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w688 emptyBook))
def g698 : Family := [[5,6,8],[6,11,16],[8,16]]
theorem w698 : Wins g698 := branching (S:=[g481,g464,g195,g33,g484]) (c:=[0,0,0,0,0,8,264,0,528,0,0,784,0,0,0,0,1032]) (by decide +kernel) (push w481 (push w464 (push w195 (push w33 (push w484 emptyBook)))))
def g699 : Family := [[5,6,8],[6,11,16],[8,16],[14,15,16]]
theorem w699 : Wins g699 := branching (S:=[g523,g262,g195,g33,g489]) (c:=[0,0,0,0,0,16,272,0,528,0,0,784,0,0,784,784,1032]) (by decide +kernel) (push w523 (push w262 (push w195 (push w33 (push w489 emptyBook)))))
def g700 : Family := [[5,6,8],[10,13],[6,11,16],[8,16],[13,14,15,16]]
theorem w700 : Wins g700 := branching (S:=[g485,g688,g689,g698,g687,g699,g671]) (c:=[0,0,0,0,0,8,272,0,528,0,781,1040,0,1290,1040,1040,1544]) (by decide +kernel) (push w485 (push w688 (push w689 (push w698 (push w687 (push w699 (push w671 emptyBook)))))))
def g701 : Family := [[5,6,7],[2,7],[7,10,13]]
theorem w701 : Wins g701 := branching (S:=[[],g689]) (c:=[0,0,7,0,0,7,7,258,0,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w689 emptyBook))
def g702 : Family := [[6,11,16],[8,16],[14,15,16]]
theorem w702 : Wins g702 := branching (S:=[[],g489]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,0,0,16,16,264]) (by decide +kernel) (push noGoals (push w489 emptyBook))
def g703 : Family := [[2,7],[7,10,13],[13,14,15]]
theorem w703 : Wins g703 := branching (S:=[g0,g568,g10,g12,g14]) (c:=[0,0,7,0,0,0,0,258,0,0,7,0,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w568 (push w10 (push w12 (push w14 emptyBook)))))
def g704 : Family := [[2,7],[7,10,13],[6,11],[13,14,15]]
theorem w704 : Wins g704 := branching (S:=[g456,g703,g671,g489,g496,g497]) (c:=[0,0,7,0,0,0,267,514,0,0,7,262,0,775,1031,1287,0]) (by decide +kernel) (push w456 (push w703 (push w671 (push w489 (push w496 (push w497 emptyBook))))))
def g705 : Family := [[5,6,7,8],[2,7],[7,10,13],[6,11,16],[8,16],[13,14,15,16]]
theorem w705 : Wins g705 := branching (S:=[g624,g697,g700,g701,g695,g702,g704]) (c:=[0,0,7,0,0,7,272,514,784,0,7,1040,0,1287,1040,1040,1544]) (by decide +kernel) (push w624 (push w697 (push w700 (push w701 (push w695 (push w702 (push w704 emptyBook)))))))
def g706 : Family := [[10,11,12],[6,11,16],[8,12,16],[14,15,16]]
theorem w706 : Wins g706 := branching (S:=[g143,g128,g451,g452,g458]) (c:=[0,0,0,0,0,0,16,0,16,0,272,528,784,0,16,16,1035]) (by decide +kernel) (push w143 (push w128 (push w451 (push w452 (push w458 emptyBook)))))
def g707 : Family := [[6,11],[8,12]]
theorem w707 : Wins g707 := branching (S:=[g457,g484]) (c:=[0,0,0,0,0,0,11,0,268,0,0,6,264,0,0,0,0]) (by decide +kernel) (push w457 (push w484 emptyBook))
def g708 : Family := [[6,11],[8,12],[14,15]]
theorem w708 : Wins g708 := branching (S:=[g458,g489,g707]) (c:=[0,0,0,0,0,0,11,0,268,0,0,6,264,0,527,526,0]) (by decide +kernel) (push w458 (push w489 (push w707 emptyBook)))
def g709 : Family := [[5,9],[9,10,11,12],[6,11,16],[8,12,16],[14,15,16]]
theorem w709 : Wins g709 := branching (S:=[g574,g450,g706,g477,g454,g455,g708]) (c:=[0,0,0,0,0,9,272,0,272,517,784,1040,1296,0,272,272,1545]) (by decide +kernel) (push w574 (push w450 (push w706 (push w477 (push w454 (push w455 (push w708 emptyBook)))))))
def g710 : Family := [[5,6,7,8],[2,7,12],[7,10,13]]
theorem w710 : Wins g710 := branching (S:=[[],g687]) (c:=[0,0,7,0,0,7,7,258,7,0,7,0,7,7,0,0,0]) (by decide +kernel) (push noGoals (push w687 emptyBook))
def g711 : Family := [[5,6,7,8],[5,9],[2,7,12],[9,10,11,12],[7,10,13]]
theorem w711 : Wins g711 := branching (S:=[g450,g649,g655,g656,g477,g710,g455]) (c:=[0,0,7,0,0,265,7,517,7,773,1031,1289,1543,7,0,0,0]) (by decide +kernel) (push w450 (push w649 (push w655 (push w656 (push w477 (push w710 (push w455 emptyBook)))))))
def g712 : Family := [[7,8],[7,10,13],[13,14,15]]
theorem w712 : Wins g712 := branching (S:=[g568,g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,8,263,0,263,0,0,519,775,1031,0]) (by decide +kernel) (push w568 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g713 : Family := [[7,13],[13,14,15]]
theorem w713 : Wins g713 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,13,0,0,0,0,0,263,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g714 : Family := [[7,10,13],[13,15]]
theorem w714 : Wins g714 := branching (S:=[[],g501]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,271,0,13,0]) (by decide +kernel) (push noGoals (push w501 emptyBook))
def g715 : Family := [[7,10,13],[13,14]]
theorem w715 : Wins g715 := branching (S:=[[],g501]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,270,13,0,0]) (by decide +kernel) (push noGoals (push w501 emptyBook))
def g716 : Family := [[6,7,8],[7,10,13],[6,11],[13,14,15]]
theorem w716 : Wins g716 := branching (S:=[g712,g568,g206,g713,g543,g714,g715]) (c:=[0,0,0,0,0,0,11,262,518,0,774,518,0,1030,1286,1542,0]) (by decide +kernel) (push w712 (push w568 (push w206 (push w713 (push w543 (push w714 (push w715 emptyBook)))))))
def g717 : Family := [[5,7,8],[5,9],[7,10,13],[13,14,15]]
theorem w717 : Wins g717 := branching (S:=[g712,g568,g206,g713,g543,g714,g715]) (c:=[0,0,0,0,0,9,0,261,517,517,773,0,0,1029,1285,1541,0]) (by decide +kernel) (push w712 (push w568 (push w206 (push w713 (push w543 (push w714 (push w715 emptyBook)))))))
def g718 : Family := [[6,7,8],[6,11]]
theorem w718 : Wins g718 := branching (S:=[g432,[]]) (c:=[0,0,0,0,0,0,11,262,262,0,0,262,0,0,0,0,0]) (by decide +kernel) (push w432 (push noGoals emptyBook))
def g719 : Family := [[5,7,8],[5,9]]
theorem w719 : Wins g719 := branching (S:=[g432,[]]) (c:=[0,0,0,0,0,9,0,261,261,261,0,0,0,0,0,0,0]) (by decide +kernel) (push w432 (push noGoals emptyBook))
def g720 : Family := [[5,6,7,8],[5,9],[6,11]]
theorem w720 : Wins g720 := branching (S:=[g718,g719,g484,g528]) (c:=[0,0,0,0,0,9,267,517,517,517,0,774,0,0,0,0,0]) (by decide +kernel) (push w718 (push w719 (push w484 (push w528 emptyBook))))
def g721 : Family := [[5,9],[7,10,13],[13,14,15]]
theorem w721 : Wins g721 := branching (S:=[g206,g528,g543]) (c:=[0,0,0,0,0,9,0,269,0,5,269,0,0,517,269,269,0]) (by decide +kernel) (push w206 (push w528 (push w543 emptyBook)))
def g722 : Family := [[7,10],[6,11]]
theorem w722 : Wins g722 := branching (S:=[g501,g484]) (c:=[0,0,0,0,0,0,11,266,0,0,263,6,0,0,0,0,0]) (by decide +kernel) (push w501 (push w484 emptyBook))
def g723 : Family := [[7,10],[6,11],[14,15]]
theorem w723 : Wins g723 := branching (S:=[g543,g489,g722]) (c:=[0,0,0,0,0,0,11,266,0,0,263,6,0,0,527,526,0]) (by decide +kernel) (push w543 (push w489 (push w722 emptyBook)))
def g724 : Family := [[5,6,7,8],[5,9],[7,10,13],[6,11],[13,14,15]]
theorem w724 : Wins g724 := branching (S:=[g716,g717,g671,g544,g720,g721,g723]) (c:=[0,0,0,0,0,9,267,517,773,773,1037,1286,0,1541,1037,1037,0]) (by decide +kernel) (push w716 (push w717 (push w671 (push w544 (push w720 (push w721 (push w723 emptyBook)))))))
def g725 : Family := [[5,6,7,8],[5,9],[2,7,12],[9,10,11,12],[7,10,13],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w725 : Wins g725 := branching (S:=[g462,g650,g657,g672,g679,g684,g686,g696,g705,g709,g711,g724]) (c:=[0,0,7,0,0,265,528,780,1036,1285,1543,1808,2057,2311,2576,2576,2828]) (by decide +kernel) (push w462 (push w650 (push w657 (push w672 (push w679 (push w684 (push w686 (push w696 (push w705 (push w709 (push w711 (push w724 emptyBook))))))))))))
def g726 : Family := [[3,4]]
theorem w726 : Wins g726 := branching (S:=[[]]) (c:=[0,0,0,4,3,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g727 : Family := [[3,4],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w727 : Wins g727 := branching (S:=[g555,g449,g726,g456]) (c:=[0,0,0,4,259,0,528,0,4,0,0,528,4,528,528,528,772]) (by decide +kernel) (push w555 (push w449 (push w726 (push w456 emptyBook))))
def g728 : Family := [[2,3]]
theorem w728 : Wins g728 := branching (S:=[[]]) (c:=[0,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g729 : Family := [[2,3],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w729 : Wins g729 := branching (S:=[g449,g728,g461]) (c:=[0,0,3,2,0,0,272,0,272,0,0,272,272,272,272,272,514]) (by decide +kernel) (push w449 (push w728 (push w461 emptyBook)))
def g730 : Family := [[2,3,4]]
theorem w730 : Wins g730 := branching (S:=[[]]) (c:=[0,0,3,2,2,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g731 : Family := [[2,3,4],[4,8,12],[13,14,15]]
theorem w731 : Wins g731 := branching (S:=[g0,g16,g10,g12,g14]) (c:=[0,0,4,4,258,0,0,0,4,0,0,0,4,516,772,1028,0]) (by decide +kernel) (push w0 (push w16 (push w10 (push w12 (push w14 emptyBook)))))
def g732 : Family := [[2,3,4],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w732 : Wins g732 := branching (S:=[g726,g580,g728,g730,g731]) (c:=[0,0,16,272,528,0,0,0,784,0,0,784,784,784,784,784,1035]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w731 emptyBook)))))
def g733 : Family := [[3,11,15]]
theorem w733 : Wins g733 := branching (S:=[[]]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals emptyBook)
def g734 : Family := [[3,11,15],[12,16]]
theorem w734 : Wins g734 := branching (S:=[g564,g733]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,272,0,0,3,268]) (by decide +kernel) (push w564 (push w733 emptyBook))
def g735 : Family := [[3,11,15],[8,12,16]]
theorem w735 : Wins g735 := branching (S:=[g585,g733]) (c:=[0,0,0,11,0,0,0,0,268,0,0,3,264,0,0,3,264]) (by decide +kernel) (push w585 (push w733 emptyBook))
def g736 : Family := [[3,15],[8,12,16]]
theorem w736 : Wins g736 := branching (S:=[g585,g564,g641,g457]) (c:=[0,0,0,15,0,0,0,0,259,0,0,0,515,0,0,3,771]) (by decide +kernel) (push w585 (push w564 (push w641 (push w457 emptyBook))))
def g737 : Family := [[3,11,15],[8,16]]
theorem w737 : Wins g737 := branching (S:=[g91,g733,g641]) (c:=[0,0,0,8,0,0,0,0,272,0,0,515,0,0,0,515,264]) (by decide +kernel) (push w91 (push w733 (push w641 emptyBook)))
def g738 : Family := [[3,11]]
theorem w738 : Wins g738 := branching (S:=[[]]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g739 : Family := [[3,11,15],[8,12,16],[14,15,16]]
theorem w739 : Wins g739 := branching (S:=[g585,g733,g738,g457]) (c:=[0,0,0,15,0,0,0,0,272,0,0,15,272,0,15,528,783]) (by decide +kernel) (push w585 (push w733 (push w738 (push w457 emptyBook))))
def g740 : Family := [[3,11],[8,12,16]]
theorem w740 : Wins g740 := branching (S:=[g585,g564,g641,g457]) (c:=[0,0,0,11,0,0,0,0,259,0,0,3,515,0,0,0,771]) (by decide +kernel) (push w585 (push w564 (push w641 (push w457 emptyBook))))
def g741 : Family := [[3,11,15],[8,12]]
theorem w741 : Wins g741 := branching (S:=[g91,g733,g457]) (c:=[0,0,0,8,0,0,0,0,268,0,0,515,264,0,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w457 emptyBook)))
def g742 : Family := [[10,13],[3,11,15],[8,12,16],[13,14,15,16]]
theorem w742 : Wins g742 := branching (S:=[g586,g734,g735,g736,g737,g739,g740,g741]) (c:=[0,0,0,13,0,0,0,0,269,0,525,781,1037,1290,525,1549,1805]) (by decide +kernel) (push w586 (push w734 (push w735 (push w736 (push w737 (push w739 (push w740 (push w741 emptyBook))))))))
def g743 : Family := [[4,10,13],[3,15]]
theorem w743 : Wins g743 := branching (S:=[g92,g117,g121,g93]) (c:=[0,0,0,15,259,0,0,0,0,0,515,0,0,771,0,3,0]) (by decide +kernel) (push w92 (push w117 (push w121 (push w93 emptyBook))))
def g744 : Family := [[4,10,13],[3,11,15],[11,16],[13,14,15,16]]
theorem w744 : Wins g744 := branching (S:=[g31,g202,g32,g743,g138,g36,g38,g39]) (c:=[0,0,0,11,267,0,0,0,0,0,523,784,0,1035,1291,1547,1803]) (by decide +kernel) (push w31 (push w202 (push w32 (push w743 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g745 : Family := [[3,11,15],[13,14,15,16]]
theorem w745 : Wins g745 := branching (S:=[[],g7]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,15,15,259,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g746 : Family := [[3,11,15],[14,15,16]]
theorem w746 : Wins g746 := branching (S:=[[],g37]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,0,15,259,15]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g747 : Family := [[3,11,15],[13,15,16]]
theorem w747 : Wins g747 := branching (S:=[[],g112]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,15,0,259,15]) (by decide +kernel) (push noGoals (push w112 emptyBook))
def g748 : Family := [[3,11],[13,14,16]]
theorem w748 : Wins g748 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,259,515,0,771]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g749 : Family := [[3,11,15],[13,14,15]]
theorem w749 : Wins g749 := branching (S:=[[],g14]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,15,15,259,0]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g750 : Family := [[4,10,13],[3,11,15],[4,12,16],[13,14,15,16]]
theorem w750 : Wins g750 := branching (S:=[g587,g734,g745,g746,g747,g748,g749]) (c:=[0,0,0,15,269,0,0,0,0,0,516,15,516,772,1028,1284,1540]) (by decide +kernel) (push w587 (push w734 (push w745 (push w746 (push w747 (push w748 (push w749 emptyBook)))))))
def g751 : Family := [[3,15],[13,14,15,16]]
theorem w751 : Wins g751 := branching (S:=[[],g7]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,0,15,15,259,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g752 : Family := [[4,8,16]]
theorem w752 : Wins g752 := branching (S:=[[]]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,0,0,0,4]) (by decide +kernel) (push noGoals emptyBook)
def g753 : Family := [[3,11,15],[4,8,12,16]]
theorem w753 : Wins g753 := branching (S:=[g591,g585,g599,g752,g22]) (c:=[0,0,0,11,259,0,0,0,515,0,0,3,771,0,0,3,1027]) (by decide +kernel) (push w591 (push w585 (push w599 (push w752 (push w22 emptyBook)))))
def g754 : Family := [[3,11],[4,8,12,16]]
theorem w754 : Wins g754 := branching (S:=[g591,g585,g599,g752,g22]) (c:=[0,0,0,11,259,0,0,0,515,0,0,3,771,0,0,0,1027]) (by decide +kernel) (push w591 (push w585 (push w599 (push w752 (push w22 emptyBook)))))
def g755 : Family := [[4,13],[3,11,15],[4,8,12,16],[13,14,15,16]]
theorem w755 : Wins g755 := branching (S:=[g106,g735,g745,g751,g746,g753,g754,g749]) (c:=[0,0,0,4,269,0,0,0,516,0,0,772,516,1028,1293,1549,1796]) (by decide +kernel) (push w106 (push w735 (push w745 (push w751 (push w746 (push w753 (push w754 (push w749 emptyBook))))))))
def g756 : Family := [[4,10,13],[3,15],[4,8,12,16],[13,14,15,16]]
theorem w756 : Wins g756 := branching (S:=[g588,g736,g587,g751,g589,g590,g592,g593]) (c:=[0,0,0,15,269,0,0,0,527,0,772,0,1039,1295,15,1539,1807]) (by decide +kernel) (push w588 (push w736 (push w587 (push w751 (push w589 (push w590 (push w592 (push w593 emptyBook))))))))
def g757 : Family := [[4,10,13],[3,11,15],[4,8,16],[13,14,15,16]]
theorem w757 : Wins g757 := branching (S:=[g589,g737,g745,g746,g747,g748,g749]) (c:=[0,0,0,15,269,0,0,0,516,0,516,15,0,772,1028,1284,1540]) (by decide +kernel) (push w589 (push w737 (push w745 (push w746 (push w747 (push w748 (push w749 emptyBook)))))))
def g758 : Family := [[3,11],[14,16]]
theorem w758 : Wins g758 := branching (S:=[g37,g738]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,0,272,0,270]) (by decide +kernel) (push w37 (push w738 emptyBook))
def g759 : Family := [[3,11,15],[14,15]]
theorem w759 : Wins g759 := branching (S:=[[],g738]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,0,15,270,0]) (by decide +kernel) (push noGoals (push w738 emptyBook))
def g760 : Family := [[4,10],[3,11,15],[4,8,12,16],[14,15,16]]
theorem w760 : Wins g760 := branching (S:=[g590,g739,g746,g758,g759]) (c:=[0,0,0,15,266,0,0,0,516,0,516,15,516,0,15,772,1028]) (by decide +kernel) (push w590 (push w739 (push w746 (push w758 (push w759 emptyBook)))))
def g761 : Family := [[3,11,15],[4,8,12]]
theorem w761 : Wins g761 := branching (S:=[g22,g733]) (c:=[0,0,0,11,264,0,0,0,260,0,0,3,260,0,0,3,0]) (by decide +kernel) (push w22 (push w733 emptyBook))
def g762 : Family := [[4,10,13],[3,11,15],[4,8,12,16],[13,15,16]]
theorem w762 : Wins g762 := branching (S:=[g588,g735,g747,g753,g590,g754,g761]) (c:=[0,0,0,15,269,0,0,0,516,0,781,15,516,1039,0,1293,1549]) (by decide +kernel) (push w588 (push w735 (push w747 (push w753 (push w590 (push w754 (push w761 emptyBook)))))))
def g763 : Family := [[4,12]]
theorem w763 : Wins g763 := branching (S:=[[]]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g764 : Family := [[3,11],[4,8,12]]
theorem w764 : Wins g764 := branching (S:=[g22,g457,g763,g240]) (c:=[0,0,0,11,259,0,0,0,515,0,0,3,771,0,0,0,0]) (by decide +kernel) (push w22 (push w457 (push w763 (push w240 emptyBook))))
def g765 : Family := [[4,10,13],[3,11],[4,8,12,16],[13,14,16]]
theorem w765 : Wins g765 := branching (S:=[g592,g740,g748,g754,g758,g764]) (c:=[0,0,0,11,269,0,0,0,516,0,781,3,516,1028,781,0,1293]) (by decide +kernel) (push w592 (push w740 (push w748 (push w754 (push w758 (push w764 emptyBook))))))
def g766 : Family := [[4,10,13],[3,11,15],[4,8,12],[13,14,15]]
theorem w766 : Wins g766 := branching (S:=[g593,g741,g749,g759,g761,g764]) (c:=[0,0,0,15,269,0,0,0,516,0,516,15,516,772,1037,1293,0]) (by decide +kernel) (push w593 (push w741 (push w749 (push w759 (push w761 (push w764 emptyBook))))))
def g767 : Family := [[6,8],[4,10,13],[3,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w767 : Wins g767 := branching (S:=[g594,g742,g744,g750,g755,g756,g757,g760,g762,g765,g766]) (c:=[0,0,0,6,262,0,520,0,774,0,1030,1286,1542,1798,2054,2310,2566]) (by decide +kernel) (push w594 (push w742 (push w744 (push w750 (push w755 (push w756 (push w757 (push w760 (push w762 (push w765 (push w766 emptyBook)))))))))))
def g768 : Family := [[2,3,4],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w768 : Wins g768 := branching (S:=[g555,g728,g730,g456]) (c:=[0,0,4,4,272,0,528,0,0,0,0,528,528,528,528,528,772]) (by decide +kernel) (push w555 (push w728 (push w730 (push w456 emptyBook))))
def g769 : Family := [[2,3,4],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w769 : Wins g769 := branching (S:=[g555,g728,g730,g456]) (c:=[0,0,4,4,272,0,528,0,528,0,0,528,528,528,528,528,772]) (by decide +kernel) (push w555 (push w728 (push w730 (push w456 emptyBook))))
def g770 : Family := [[2,3,4],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w770 : Wins g770 := branching (S:=[g726,g580,g728,g730,g731]) (c:=[0,0,16,272,528,0,784,0,784,0,0,0,784,784,784,784,1030]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w731 emptyBook)))))
def g771 : Family := [[2,3,4],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w771 : Wins g771 := branching (S:=[g555,g728,g730,g456]) (c:=[0,0,4,4,272,0,528,0,528,0,0,528,0,528,528,528,772]) (by decide +kernel) (push w555 (push w728 (push w730 (push w456 emptyBook))))
def g772 : Family := [[2,3,4],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w772 : Wins g772 := branching (S:=[g726,g580,g728,g730,g489]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,784,0,784,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w489 emptyBook)))))
def g773 : Family := [[2,3,4],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w773 : Wins g773 := branching (S:=[g726,g580,g728,g730,g496]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,784,784,0,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w496 emptyBook)))))
def g774 : Family := [[2,3,4],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w774 : Wins g774 := branching (S:=[g726,g580,g728,g730,g497]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,784,784,784,0,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w497 emptyBook)))))
def g775 : Family := [[2,3,4],[6,11],[4,8,12],[13,14,15]]
theorem w775 : Wins g775 := branching (S:=[g456,g461,g731,g489,g496,g497]) (c:=[0,0,4,4,258,0,523,0,4,0,0,518,4,772,1028,1284,0]) (by decide +kernel) (push w456 (push w461 (push w731 (push w489 (push w496 (push w497 emptyBook))))))
def g776 : Family := [[2,3,4],[6,7,8],[2,7,12],[4,7,10,13],[3,7,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w776 : Wins g776 := branching (S:=[g727,g581,g729,g732,g767,g768,g769,g770,g771,g772,g773,g774,g775]) (c:=[0,0,7,263,519,0,775,1026,1287,0,1543,1799,2055,2311,2567,2823,3079]) (by decide +kernel) (push w727 (push w581 (push w729 (push w732 (push w767 (push w768 (push w769 (push w770 (push w771 (push w772 (push w773 (push w774 (push w775 emptyBook)))))))))))))
def g777 : Family := [[3,4],[4,8,12],[13,14,15]]
theorem w777 : Wins g777 := branching (S:=[g0,g16,g10,g12,g14]) (c:=[0,0,0,4,259,0,0,0,4,0,0,0,4,516,772,1028,0]) (by decide +kernel) (push w0 (push w16 (push w10 (push w12 (push w14 emptyBook)))))
def g778 : Family := [[3,4],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w778 : Wins g778 := branching (S:=[g556,g582,g726,g777]) (c:=[0,0,0,4,259,0,0,0,528,0,0,528,528,528,528,528,779]) (by decide +kernel) (push w556 (push w582 (push w726 (push w777 emptyBook))))
def g779 : Family := [[2,3],[13,14,15]]
theorem w779 : Wins g779 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,3,2,0,0,0,0,0,0,0,0,0,258,514,770,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g780 : Family := [[2,3],[8,12],[13,14,15]]
theorem w780 : Wins g780 := branching (S:=[g16,g779,g458,g459,g460]) (c:=[0,0,3,2,0,0,0,0,268,0,0,0,264,514,770,1026,0]) (by decide +kernel) (push w16 (push w779 (push w458 (push w459 (push w460 emptyBook)))))
def g781 : Family := [[2,3],[11,16],[8,12,16],[13,14,15,16]]
theorem w781 : Wins g781 := branching (S:=[g582,g728,g780]) (c:=[0,0,3,2,0,0,0,0,272,0,0,272,272,272,272,272,523]) (by decide +kernel) (push w582 (push w728 (push w780 emptyBook)))
def g782 : Family := [[5,8],[11,15]]
theorem w782 : Wins g782 := branching (S:=[g91,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w262 emptyBook))
def g783 : Family := [[3,4],[4,10,13],[3,11,15]]
theorem w783 : Wins g783 := branching (S:=[g91,g117,g733,g92]) (c:=[0,0,0,4,259,0,0,0,0,0,516,771,0,516,0,771,0]) (by decide +kernel) (push w91 (push w117 (push w733 (push w92 emptyBook))))
def g784 : Family := [[5,8],[3,11,15]]
theorem w784 : Wins g784 := branching (S:=[g91,g733,g262]) (c:=[0,0,0,5,0,264,0,0,261,0,0,515,0,0,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w262 emptyBook)))
def g785 : Family := [[3,4],[5,8],[4,10,13],[3,11,15]]
theorem w785 : Wins g785 := branching (S:=[g782,g688,g783,g784,g607]) (c:=[0,0,0,4,259,520,0,0,517,0,772,1027,0,772,0,1027,0]) (by decide +kernel) (push w782 (push w688 (push w783 (push w784 (push w607 emptyBook)))))
def g786 : Family := [[4,10,13],[11,15]]
theorem w786 : Wins g786 := branching (S:=[g91,g92]) (c:=[0,0,0,0,10,0,0,0,0,0,4,271,0,4,0,267,0]) (by decide +kernel) (push w91 (push w92 emptyBook))
def g787 : Family := [[5,8],[4,10,13],[11,15]]
theorem w787 : Wins g787 := branching (S:=[g562,g786,g782,g607]) (c:=[0,0,0,0,5,264,0,0,261,0,516,783,0,516,0,779,0]) (by decide +kernel) (push w562 (push w786 (push w782 (push w607 emptyBook))))
def g788 : Family := [[10,13],[3,11,15]]
theorem w788 : Wins g788 := branching (S:=[g91,g733,g117]) (c:=[0,0,0,10,0,0,0,0,0,0,269,515,0,266,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w117 emptyBook)))
def g789 : Family := [[5,8],[10,13],[3,11,15]]
theorem w789 : Wins g789 := branching (S:=[g562,g788,g784,g688]) (c:=[0,0,0,5,0,264,0,0,261,0,525,771,0,522,0,771,0]) (by decide +kernel) (push w562 (push w788 (push w784 (push w688 emptyBook))))
def g790 : Family := [[4,13],[3,11,15]]
theorem w790 : Wins g790 := branching (S:=[g91,g733,g121]) (c:=[0,0,0,4,269,0,0,0,0,0,0,515,0,260,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w121 emptyBook)))
def g791 : Family := [[4,10,13],[3,11,15]]
theorem w791 : Wins g791 := branching (S:=[g92,g733]) (c:=[0,0,0,11,266,0,0,0,0,0,260,3,0,260,0,3,0]) (by decide +kernel) (push w92 (push w733 emptyBook))
def g792 : Family := [[4,10],[3,11,15]]
theorem w792 : Wins g792 := branching (S:=[g91,g733,g93]) (c:=[0,0,0,4,266,0,0,0,0,0,260,515,0,0,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w93 emptyBook)))
def g793 : Family := [[4,10,13],[3,11]]
theorem w793 : Wins g793 := branching (S:=[g92,g117,g121,g93]) (c:=[0,0,0,11,259,0,0,0,0,0,515,3,0,771,0,0,0]) (by decide +kernel) (push w92 (push w117 (push w121 (push w93 emptyBook))))
def g794 : Family := [[2,3,4],[2,12],[4,10,13],[3,11,15]]
theorem w794 : Wins g794 := branching (S:=[g783,g786,g788,g790,g743,g791,g792,g793]) (c:=[0,0,12,258,514,0,0,0,0,0,770,1026,1282,1538,0,1794,0]) (by decide +kernel) (push w783 (push w786 (push w788 (push w790 (push w743 (push w791 (push w792 (push w793 emptyBook))))))))
def g795 : Family := [[5,8],[4,13]]
theorem w795 : Wins g795 := branching (S:=[g262,g121]) (c:=[0,0,0,0,13,264,0,0,261,0,0,0,0,4,0,0,0]) (by decide +kernel) (push w262 (push w121 emptyBook))
def g796 : Family := [[5,8],[4,13],[3,11,15]]
theorem w796 : Wins g796 := branching (S:=[g782,g784,g790,g795]) (c:=[0,0,0,4,269,520,0,0,517,0,0,771,0,260,0,771,0]) (by decide +kernel) (push w782 (push w784 (push w790 (push w795 emptyBook))))
def g797 : Family := [[5,8],[4,10]]
theorem w797 : Wins g797 := branching (S:=[g262,g93]) (c:=[0,0,0,0,10,264,0,0,261,0,4,0,0,0,0,0,0]) (by decide +kernel) (push w262 (push w93 emptyBook))
def g798 : Family := [[5,8],[4,10,13],[3,15]]
theorem w798 : Wins g798 := branching (S:=[g607,g688,g743,g795,g797]) (c:=[0,0,0,15,259,520,0,0,517,0,771,0,0,1027,0,3,0]) (by decide +kernel) (push w607 (push w688 (push w743 (push w795 (push w797 emptyBook)))))
def g799 : Family := [[5,8],[4,10,13],[3,11,15]]
theorem w799 : Wins g799 := branching (S:=[g786,g788,g791,g784,g607]) (c:=[0,0,0,5,261,520,0,0,517,0,772,1027,0,772,0,1027,0]) (by decide +kernel) (push w786 (push w788 (push w791 (push w784 (push w607 emptyBook)))))
end StripBook.Higher.Jagged.Sharp
