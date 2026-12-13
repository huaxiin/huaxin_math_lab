import X07
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g1600 : Family := [[4,16],[13,14,16]]
theorem w1600 : Wins g1600 := branching (S:=[[],g14]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,0,16,16,0,260]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g1601 : Family := [[6,9],[9,10,11],[13,14,15]]
theorem w1601 : Wins g1601 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,0,0,0,9,0,0,262,9,9,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g1602 : Family := [[6,9],[9,10,11],[4,16],[13,14,15,16]]
theorem w1602 : Wins g1602 := branching (S:=[g1428,g42,g1590,g1598,g1599,g1600,g1601]) (c:=[0,0,0,0,16,0,265,0,0,518,265,265,0,777,1033,1289,1540]) (by decide +kernel) (push w1428 (push w42 (push w1590 (push w1598 (push w1599 (push w1600 (push w1601 emptyBook)))))))
def g1603 : Family := [[4,12],[14,15]]
theorem w1603 : Wins g1603 := branching (S:=[g10,g763]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,0,271,270,0]) (by decide +kernel) (push w10 (push w763 emptyBook))
def g1604 : Family := [[6,9],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w1604 : Wins g1604 := branching (S:=[g1401,g43,g1591,g1598,g1603]) (c:=[0,0,0,0,16,0,265,0,0,518,265,265,777,0,16,16,1033]) (by decide +kernel) (push w1401 (push w43 (push w1591 (push w1598 (push w1603 emptyBook)))))
def g1605 : Family := [[10,11,12],[4,12,16],[13,15,16]]
theorem w1605 : Wins g1605 := branching (S:=[g6,g452,g143,g12]) (c:=[0,0,0,0,12,0,0,0,0,0,12,12,272,528,0,528,780]) (by decide +kernel) (push w6 (push w452 (push w143 (push w12 emptyBook))))
def g1606 : Family := [[4,12],[13,15]]
theorem w1606 : Wins g1606 := branching (S:=[g12,g763]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,271,0,269,0]) (by decide +kernel) (push w12 (push w763 emptyBook))
def g1607 : Family := [[6,9],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w1607 : Wins g1607 := branching (S:=[g1401,g44,g1605,g1599,g1606]) (c:=[0,0,0,0,16,0,265,0,0,518,265,265,777,16,0,16,1033]) (by decide +kernel) (push w1401 (push w44 (push w1605 (push w1599 (push w1606 emptyBook)))))
def g1608 : Family := [[4,12],[13,14]]
theorem w1608 : Wins g1608 := branching (S:=[g14,g763]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,270,269,0,0]) (by decide +kernel) (push w14 (push w763 emptyBook))
def g1609 : Family := [[6,9],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w1609 : Wins g1609 := branching (S:=[g1401,g45,g1592,g1600,g1608]) (c:=[0,0,0,0,16,0,265,0,0,518,265,265,777,16,16,0,1033]) (by decide +kernel) (push w1401 (push w45 (push w1592 (push w1600 (push w1608 emptyBook)))))
def g1610 : Family := [[10,11,12],[4,12],[13,14,15]]
theorem w1610 : Wins g1610 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,0,0,12,12,260,524,780,1036,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g1611 : Family := [[6,9],[9,10,11,12],[4,12],[13,14,15]]
theorem w1611 : Wins g1611 := branching (S:=[g1429,g46,g1610,g1601,g1603,g1606,g1608]) (c:=[0,0,0,0,12,0,265,0,0,518,265,265,772,1033,1289,1545,0]) (by decide +kernel) (push w1429 (push w46 (push w1610 (push w1601 (push w1603 (push w1606 (push w1608 emptyBook)))))))
def g1612 : Family := [[5,6,7],[6,9],[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[4,12,16],[13,14,15,16]]
theorem w1612 : Wins g1612 := branching (S:=[g1330,g1430,g1475,g1560,g1593,g1595,g1597,g1602,g1604,g1607,g1609,g1611]) (c:=[0,0,7,0,263,7,521,777,0,1030,1287,1543,1799,2055,2311,2567,2823]) (by decide +kernel) (push w1330 (push w1430 (push w1475 (push w1560 (push w1593 (push w1595 (push w1597 (push w1602 (push w1604 (push w1607 (push w1609 (push w1611 emptyBook))))))))))))
def g1613 : Family := [[0,8],[13,14,15,16]]
theorem w1613 : Wins g1613 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1614 : Family := [[0,8],[14,15,16]]
theorem w1614 : Wins g1614 := branching (S:=[g5,g35,g37,g10]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1615 : Family := [[0,8],[13,15,16]]
theorem w1615 : Wins g1615 := branching (S:=[g6,g35,g112,g12]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,256,0,512,768]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1616 : Family := [[0,8],[13,14,16]]
theorem w1616 : Wins g1616 := branching (S:=[g7,g37,g112,g14]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,256,512,0,768]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1617 : Family := [[0,8],[13,14,15]]
theorem w1617 : Wins g1617 := branching (S:=[g0,g10,g12,g14]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1618 : Family := [[0,8],[4,7,13],[7,11,15],[13,14,15,16]]
theorem w1618 : Wins g1618 := branching (S:=[g108,g1613,g1219,g1614,g1615,g1616,g1617]) (c:=[8,0,0,0,263,0,0,525,0,0,0,263,0,775,1031,1287,1543]) (by decide +kernel) (push w108 (push w1613 (push w1219 (push w1614 (push w1615 (push w1616 (push w1617 emptyBook)))))))
def g1619 : Family := [[0,8],[4,8,16],[13,14,15,16]]
theorem w1619 : Wins g1619 := branching (S:=[g3,g42,g5,g6,g7,g0]) (c:=[8,0,0,0,8,0,0,0,256,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w42 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1620 : Family := [[0,8],[10,12],[4,8,12,16],[13,14,15,16]]
theorem w1620 : Wins g1620 := branching (S:=[g141,g1596,g1613,g1619,g996,g997,g998,g999]) (c:=[8,0,0,0,8,0,0,0,256,0,524,0,778,1032,1288,1544,1800]) (by decide +kernel) (push w141 (push w1596 (push w1613 (push w1619 (push w996 (push w997 (push w998 (push w999 emptyBook))))))))
def g1621 : Family := [[0,8],[10,11],[4,8,16],[13,14,15,16]]
theorem w1621 : Wins g1621 := branching (S:=[g142,g1590,g1619,g1010,g1014,g1018,g419]) (c:=[8,0,0,0,8,0,0,0,256,0,523,522,0,776,1032,1288,1544]) (by decide +kernel) (push w142 (push w1590 (push w1619 (push w1010 (push w1014 (push w1018 (push w419 emptyBook)))))))
def g1622 : Family := [[11,12],[14,15,16]]
theorem w1622 : Wins g1622 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,0,267,523,779]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1623 : Family := [[10,11,12],[15,16]]
theorem w1623 : Wins g1623 := branching (S:=[g35,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,0,0,272,271]) (by decide +kernel) (push w35 (push w143 emptyBook))
def g1624 : Family := [[0,8],[10,11,12],[4,8,12,16],[14,15,16]]
theorem w1624 : Wins g1624 := branching (S:=[g144,g1591,g1622,g996,g1010,g1623,g1012,g1145]) (c:=[8,0,0,0,8,0,0,0,256,0,520,776,1032,0,1288,1544,1800]) (by decide +kernel) (push w144 (push w1591 (push w1622 (push w996 (push w1010 (push w1623 (push w1012 (push w1145 emptyBook))))))))
def g1625 : Family := [[11,12],[13,15,16]]
theorem w1625 : Wins g1625 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,267,0,523,779]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1626 : Family := [[0,8],[10,11,12],[4,8,12,16],[13,15,16]]
theorem w1626 : Wins g1626 := branching (S:=[g145,g1605,g1625,g997,g1014,g1623,g1015,g1147]) (c:=[8,0,0,0,8,0,0,0,256,0,520,776,1032,1288,0,1544,1800]) (by decide +kernel) (push w145 (push w1605 (push w1625 (push w997 (push w1014 (push w1623 (push w1015 (push w1147 emptyBook))))))))
def g1627 : Family := [[0,8],[10,11,12],[4,8,12,16],[13,14,16]]
theorem w1627 : Wins g1627 := branching (S:=[g146,g1592,g1017,g998,g1018,g1012,g1015,g1019]) (c:=[8,0,0,0,8,0,0,0,256,0,520,776,1032,1288,1544,0,1800]) (by decide +kernel) (push w146 (push w1592 (push w1017 (push w998 (push w1018 (push w1012 (push w1015 (push w1019 emptyBook))))))))
def g1628 : Family := [[0,8],[4,7,10,13]]
theorem w1628 : Wins g1628 := branching (S:=[g109,g500,g92,g503,g78]) (c:=[8,0,0,0,256,0,0,512,0,0,768,0,0,1024,0,0,0]) (by decide +kernel) (push w109 (push w500 (push w92 (push w503 (push w78 emptyBook)))))
def g1629 : Family := [[0,8],[4,7,10]]
theorem w1629 : Wins g1629 := branching (S:=[g78,g501,g93,g398]) (c:=[8,0,0,0,256,0,0,512,0,0,768,0,0,0,0,0,0]) (by decide +kernel) (push w78 (push w501 (push w93 (push w398 emptyBook))))
def g1630 : Family := [[0,8],[13,14]]
theorem w1630 : Wins g1630 := branching (S:=[g14,g1218]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1218 emptyBook))
def g1631 : Family := [[0,8],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w1631 : Wins g1631 := branching (S:=[g115,g1617,g1220,g1628,g1629,g1630]) (c:=[8,0,0,0,263,0,0,527,0,0,263,783,0,1039,783,1287,0]) (by decide +kernel) (push w115 (push w1617 (push w1220 (push w1628 (push w1629 (push w1630 emptyBook))))))
def g1632 : Family := [[0,8],[2,7,12],[10,11,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1632 : Wins g1632 := branching (S:=[g148,g1233,g1431,g1224,g1593,g1618,g1620,g1621,g1624,g1626,g1627,g1631]) (c:=[8,0,263,0,519,0,0,780,1024,0,1292,1543,1799,2055,2311,2567,2828]) (by decide +kernel) (push w148 (push w1233 (push w1431 (push w1224 (push w1593 (push w1618 (push w1620 (push w1621 (push w1624 (push w1626 (push w1627 (push w1631 emptyBook))))))))))))
def g1633 : Family := [[9,11,12],[12,16],[13,14,15,16]]
theorem w1633 : Wins g1633 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,12,0,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1634 : Family := [[0,8],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w1634 : Wins g1634 := branching (S:=[g96,g1633,g140,g151,g152,g153,g154,g155,g156]) (c:=[8,0,0,0,0,0,0,0,256,520,0,776,1032,1288,1544,1800,2056]) (by decide +kernel) (push w96 (push w1633 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook)))))))))
def g1635 : Family := [[0,8],[4,13]]
theorem w1635 : Wins g1635 := branching (S:=[g121,g1218]) (c:=[8,0,0,0,269,0,0,0,0,0,0,0,0,260,0,0,0]) (by decide +kernel) (push w121 (push w1218 emptyBook))
def g1636 : Family := [[0,8],[14,16]]
theorem w1636 : Wins g1636 := branching (S:=[g37,g1218]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w1218 emptyBook))
def g1637 : Family := [[0,8],[11,15],[14,15,16]]
theorem w1637 : Wins g1637 := branching (S:=[g118,g1218,g1636]) (c:=[8,0,0,0,0,0,0,0,0,0,0,271,0,0,271,523,271]) (by decide +kernel) (push w118 (push w1218 (push w1636 emptyBook)))
def g1638 : Family := [[0,8],[4,13],[13,14,16]]
theorem w1638 : Wins g1638 := branching (S:=[g124,g1218,g1636]) (c:=[8,0,0,0,269,0,0,0,0,0,0,0,0,516,269,0,269]) (by decide +kernel) (push w124 (push w1218 (push w1636 emptyBook)))
def g1639 : Family := [[0,8],[4,13],[11,15],[13,14,15,16]]
theorem w1639 : Wins g1639 := branching (S:=[g125,g1219,g1635,g1637,g1638]) (c:=[8,0,0,0,269,0,0,0,0,0,0,527,0,772,269,1035,269]) (by decide +kernel) (push w125 (push w1219 (push w1635 (push w1637 (push w1638 emptyBook)))))
def g1640 : Family := [[9,12],[4,12,16],[13,14,15,16]]
theorem w1640 : Wins g1640 := branching (S:=[g3,g42,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,12,0,0,265,524,780,1036,1292]) (by decide +kernel) (push w3 (push w42 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1641 : Family := [[9,11],[4,16],[13,14,15,16]]
theorem w1641 : Wins g1641 := branching (S:=[g4,g42,g54]) (c:=[0,0,0,0,16,0,0,0,0,267,0,265,0,16,16,16,516]) (by decide +kernel) (push w4 (push w42 (push w54 emptyBook)))
def g1642 : Family := [[9,11,12],[4,12,16],[14,15,16]]
theorem w1642 : Wins g1642 := branching (S:=[g5,g4,g56,g10]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,272,0,528,528,780]) (by decide +kernel) (push w5 (push w4 (push w56 (push w10 emptyBook))))
def g1643 : Family := [[9,11,12],[4,12,16],[13,15,16]]
theorem w1643 : Wins g1643 := branching (S:=[g6,g4,g56,g12]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,272,528,0,528,780]) (by decide +kernel) (push w6 (push w4 (push w56 (push w12 emptyBook))))
def g1644 : Family := [[9,11,12],[4,12,16],[13,14,16]]
theorem w1644 : Wins g1644 := branching (S:=[g7,g4,g56,g14]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,272,528,528,0,780]) (by decide +kernel) (push w7 (push w4 (push w56 (push w14 emptyBook))))
def g1645 : Family := [[4,7,13],[7,11,15],[13,14,15]]
theorem w1645 : Wins g1645 := branching (S:=[g0,g91,g10,g970,g14]) (c:=[0,0,0,0,7,0,0,269,0,0,0,7,0,519,781,1031,0]) (by decide +kernel) (push w0 (push w91 (push w10 (push w970 (push w14 emptyBook)))))
def g1646 : Family := [[2,7,12],[9,11,12],[4,7,13],[7,11,15],[4,12,16],[13,14,15,16]]
theorem w1646 : Wins g1646 := branching (S:=[g41,g1633,g125,g108,g1640,g1641,g1642,g1643,g1644,g1645]) (c:=[0,0,7,0,263,0,0,524,0,780,0,1031,1287,1543,1799,2055,2316]) (by decide +kernel) (push w41 (push w1633 (push w125 (push w108 (push w1640 (push w1641 (push w1642 (push w1643 (push w1644 (push w1645 emptyBook))))))))))
def g1647 : Family := [[9,12],[14,15,16]]
theorem w1647 : Wins g1647 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,0,265,521,777]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1648 : Family := [[9,12],[13,15,16]]
theorem w1648 : Wins g1648 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,265,0,521,777]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1649 : Family := [[9,12],[13,14,16]]
theorem w1649 : Wins g1649 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,265,521,0,777]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1650 : Family := [[9,12],[13,14,15]]
theorem w1650 : Wins g1650 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,265,521,777,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1651 : Family := [[0,8],[9,12],[4,8,12,16],[13,14,15,16]]
theorem w1651 : Wins g1651 := branching (S:=[g151,g1640,g1613,g1619,g1647,g1648,g1649,g1650]) (c:=[8,0,0,0,8,0,0,0,256,524,0,0,777,1032,1288,1544,1800]) (by decide +kernel) (push w151 (push w1640 (push w1613 (push w1619 (push w1647 (push w1648 (push w1649 (push w1650 emptyBook))))))))
def g1652 : Family := [[9,11],[14,15,16]]
theorem w1652 : Wins g1652 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,0,265,521,777]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1653 : Family := [[9,11],[13,15,16]]
theorem w1653 : Wins g1653 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,265,0,521,777]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1654 : Family := [[9,11],[13,14,16]]
theorem w1654 : Wins g1654 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,265,521,0,777]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1655 : Family := [[0,8],[9,11],[4,8,16],[13,14,15,16]]
theorem w1655 : Wins g1655 := branching (S:=[g152,g1641,g1619,g1652,g1653,g1654,g54]) (c:=[8,0,0,0,8,0,0,0,256,523,0,521,0,776,1032,1288,1544]) (by decide +kernel) (push w152 (push w1641 (push w1619 (push w1652 (push w1653 (push w1654 (push w54 emptyBook)))))))
def g1656 : Family := [[9,11,12],[15,16]]
theorem w1656 : Wins g1656 := branching (S:=[g35,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,0,0,272,271]) (by decide +kernel) (push w35 (push w56 emptyBook))
def g1657 : Family := [[9,11,12],[14,16]]
theorem w1657 : Wins g1657 := branching (S:=[g37,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,0,272,0,270]) (by decide +kernel) (push w37 (push w56 emptyBook))
def g1658 : Family := [[9,11,12],[14,15]]
theorem w1658 : Wins g1658 := branching (S:=[g10,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,0,271,270,0]) (by decide +kernel) (push w10 (push w56 emptyBook))
def g1659 : Family := [[0,8],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w1659 : Wins g1659 := branching (S:=[g153,g1642,g1622,g1647,g1652,g1656,g1657,g1658]) (c:=[8,0,0,0,8,0,0,0,256,520,0,776,1032,0,1288,1544,1800]) (by decide +kernel) (push w153 (push w1642 (push w1622 (push w1647 (push w1652 (push w1656 (push w1657 (push w1658 emptyBook))))))))
def g1660 : Family := [[9,11,12],[13,16]]
theorem w1660 : Wins g1660 := branching (S:=[g112,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,272,0,0,269]) (by decide +kernel) (push w112 (push w56 emptyBook))
def g1661 : Family := [[9,11,12],[13,15]]
theorem w1661 : Wins g1661 := branching (S:=[g12,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,271,0,269,0]) (by decide +kernel) (push w12 (push w56 emptyBook))
def g1662 : Family := [[0,8],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w1662 : Wins g1662 := branching (S:=[g154,g1643,g1625,g1648,g1653,g1656,g1660,g1661]) (c:=[8,0,0,0,8,0,0,0,256,520,0,776,1032,1288,0,1544,1800]) (by decide +kernel) (push w154 (push w1643 (push w1625 (push w1648 (push w1653 (push w1656 (push w1660 (push w1661 emptyBook))))))))
def g1663 : Family := [[9,11,12],[13,14]]
theorem w1663 : Wins g1663 := branching (S:=[g14,g56]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,9,270,269,0,0]) (by decide +kernel) (push w14 (push w56 emptyBook))
def g1664 : Family := [[0,8],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w1664 : Wins g1664 := branching (S:=[g155,g1644,g1017,g1649,g1654,g1657,g1660,g1663]) (c:=[8,0,0,0,8,0,0,0,256,520,0,776,1032,1288,1544,0,1800]) (by decide +kernel) (push w155 (push w1644 (push w1017 (push w1649 (push w1654 (push w1657 (push w1660 (push w1663 emptyBook))))))))
def g1665 : Family := [[9,11,12],[4,12],[13,14,15]]
theorem w1665 : Wins g1665 := branching (S:=[g0,g54,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,260,524,780,1036,0]) (by decide +kernel) (push w0 (push w54 (push w10 (push w12 (push w14 emptyBook)))))
def g1666 : Family := [[11,12],[13,14,15]]
theorem w1666 : Wins g1666 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,267,523,779,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1667 : Family := [[0,8],[9,11,12],[4,8,12],[13,14,15]]
theorem w1667 : Wins g1667 := branching (S:=[g156,g1665,g1666,g1650,g54,g1658,g1661,g1663]) (c:=[8,0,0,0,8,0,0,0,256,520,0,776,1032,1288,1544,1800,0]) (by decide +kernel) (push w156 (push w1665 (push w1666 (push w1650 (push w54 (push w1658 (push w1661 (push w1663 emptyBook))))))))
def g1668 : Family := [[0,8],[2,7,12],[9,11,12],[4,7,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1668 : Wins g1668 := branching (S:=[g157,g1234,g1634,g1639,g1646,g1618,g1651,g1655,g1659,g1662,g1664,g1667]) (c:=[8,0,263,0,519,0,0,780,1024,1292,0,1543,1799,2055,2311,2567,2823]) (by decide +kernel) (push w157 (push w1234 (push w1634 (push w1639 (push w1646 (push w1618 (push w1651 (push w1655 (push w1659 (push w1662 (push w1664 (push w1667 emptyBook))))))))))))
def g1669 : Family := [[0,8],[0,2,6],[4,8,12,16],[13,14,15,16]]
theorem w1669 : Wins g1669 := branching (S:=[g184,g18,g1,g19,g20,g23,g24,g25,g26]) (c:=[8,0,256,0,512,0,256,0,768,0,0,0,1024,1280,1536,1792,2048]) (by decide +kernel) (push w184 (push w18 (push w1 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1670 : Family := [[0,8],[0,2,6,10],[4,8,16],[13,14,15,16]]
theorem w1670 : Wins g1670 := branching (S:=[g158,g20,g1435,g42,g1436,g1437,g1438,g1439]) (c:=[8,0,256,0,520,0,256,0,768,0,256,0,0,1032,1288,1544,1800]) (by decide +kernel) (push w158 (push w20 (push w1435 (push w42 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1671 : Family := [[0,2,6]]
theorem w1671 : Wins g1671 := branching (S:=[[]]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1672 : Family := [[0,2,6,10],[14,15]]
theorem w1672 : Wins g1672 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[14,0,270,0,0,0,526,0,0,0,782,0,0,0,1039,1038,0]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1673 : Family := [[0,8],[0,2,6,10],[4,8,12,16],[14,15,16]]
theorem w1673 : Wins g1673 := branching (S:=[g203,g23,g1436,g43,g67,g68,g1672]) (c:=[8,0,256,0,520,0,256,0,768,0,256,0,520,0,1024,1280,1544]) (by decide +kernel) (push w203 (push w23 (push w1436 (push w43 (push w67 (push w68 (push w1672 emptyBook)))))))
def g1674 : Family := [[2,6,10],[13,15,16]]
theorem w1674 : Wins g1674 := branching (S:=[g6,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w187 emptyBook))
def g1675 : Family := [[0,2,6,10],[13,15]]
theorem w1675 : Wins g1675 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[13,0,269,0,0,0,525,0,0,0,781,0,0,1039,0,1037,0]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1676 : Family := [[0,8],[0,2,6,10],[4,8,12,16],[13,15,16]]
theorem w1676 : Wins g1676 := branching (S:=[g1674,g24,g1437,g44,g67,g72,g1675]) (c:=[8,0,256,0,520,0,256,0,768,0,256,0,520,1024,0,1280,1544]) (by decide +kernel) (push w1674 (push w24 (push w1437 (push w44 (push w67 (push w72 (push w1675 emptyBook)))))))
def g1677 : Family := [[2,6,10],[13,14,16]]
theorem w1677 : Wins g1677 := branching (S:=[g7,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w187 emptyBook))
def g1678 : Family := [[0,2,6,10],[13,14]]
theorem w1678 : Wins g1678 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[13,0,269,0,0,0,525,0,0,0,781,0,0,1038,1037,0,0]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1679 : Family := [[0,8],[0,2,6,10],[4,8,12,16],[13,14,16]]
theorem w1679 : Wins g1679 := branching (S:=[g1677,g25,g1438,g45,g68,g72,g1678]) (c:=[8,0,256,0,520,0,256,0,768,0,256,0,520,1024,1280,0,1544]) (by decide +kernel) (push w1677 (push w25 (push w1438 (push w45 (push w68 (push w72 (push w1678 emptyBook)))))))
def g1680 : Family := [[0,2,6],[13,14,15]]
theorem w1680 : Wins g1680 := branching (S:=[g0,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1671 emptyBook))
def g1681 : Family := [[6,9],[0,2,6,10],[9,10,12],[13,14,15]]
theorem w1681 : Wins g1681 := branching (S:=[g163,g1425,g999,g1680,g1439,g1672,g1675,g1678]) (c:=[6,0,6,0,0,0,265,0,0,518,777,0,1033,1289,1545,1801,0]) (by decide +kernel) (push w163 (push w1425 (push w999 (push w1680 (push w1439 (push w1672 (push w1675 (push w1678 emptyBook))))))))
def g1682 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1682 : Wins g1682 := branching (S:=[g164,g1381,g1440,g1451,g1597,g1620,g1669,g1670,g1673,g1676,g1679,g1681]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1545,0,1801,2057,2313,2569,2824]) (by decide +kernel) (push w164 (push w1381 (push w1440 (push w1451 (push w1597 (push w1620 (push w1669 (push w1670 (push w1673 (push w1676 (push w1679 (push w1681 emptyBook))))))))))))
def g1683 : Family := [[0,8],[0,2,6],[4,8,16],[13,14,15,16]]
theorem w1683 : Wins g1683 := branching (S:=[g184,g20,g1433,g42,g62,g63,g64,g1680]) (c:=[8,0,256,0,520,0,256,0,768,0,0,0,0,1024,1280,1536,1800]) (by decide +kernel) (push w184 (push w20 (push w1433 (push w42 (push w62 (push w63 (push w64 (push w1680 emptyBook))))))))
def g1684 : Family := [[0,2,6],[14,15,16]]
theorem w1684 : Wins g1684 := branching (S:=[g5,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w1671 emptyBook))
def g1685 : Family := [[0,2,6,10],[15,16]]
theorem w1685 : Wins g1685 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[15,0,271,0,0,0,527,0,0,0,783,0,0,0,0,1040,1039]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1686 : Family := [[0,2,6,10],[14,16]]
theorem w1686 : Wins g1686 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[14,0,270,0,0,0,526,0,0,0,782,0,0,0,1040,0,1038]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1687 : Family := [[6,9],[0,2,6,10],[9,10,11],[14,15,16]]
theorem w1687 : Wins g1687 := branching (S:=[g166,g1442,g1010,g1684,g1436,g1685,g1686,g1672]) (c:=[6,0,6,0,0,0,265,0,0,518,777,1033,0,0,1289,1545,1801]) (by decide +kernel) (push w166 (push w1442 (push w1010 (push w1684 (push w1436 (push w1685 (push w1686 (push w1672 emptyBook))))))))
def g1688 : Family := [[0,2,6],[13,15,16]]
theorem w1688 : Wins g1688 := branching (S:=[g6,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w1671 emptyBook))
def g1689 : Family := [[0,2,6,10],[13,16]]
theorem w1689 : Wins g1689 := branching (S:=[g187,g1256,g1424,g1671,g1434]) (c:=[13,0,269,0,0,0,525,0,0,0,781,0,0,1040,0,0,1037]) (by decide +kernel) (push w187 (push w1256 (push w1424 (push w1671 (push w1434 emptyBook)))))
def g1690 : Family := [[6,9],[0,2,6,10],[9,10,11],[13,15,16]]
theorem w1690 : Wins g1690 := branching (S:=[g167,g1444,g1014,g1688,g1437,g1685,g1689,g1675]) (c:=[6,0,6,0,0,0,265,0,0,518,777,1033,0,1289,0,1545,1801]) (by decide +kernel) (push w167 (push w1444 (push w1014 (push w1688 (push w1437 (push w1685 (push w1689 (push w1675 emptyBook))))))))
def g1691 : Family := [[0,2,6],[13,14,16]]
theorem w1691 : Wins g1691 := branching (S:=[g7,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w1671 emptyBook))
def g1692 : Family := [[6,9],[0,2,6,10],[9,10,11],[13,14,16]]
theorem w1692 : Wins g1692 := branching (S:=[g168,g1446,g1018,g1691,g1438,g1686,g1689,g1678]) (c:=[6,0,6,0,0,0,265,0,0,518,777,1033,0,1289,1545,0,1801]) (by decide +kernel) (push w168 (push w1446 (push w1018 (push w1691 (push w1438 (push w1686 (push w1689 (push w1678 emptyBook))))))))
def g1693 : Family := [[6,9],[0,2,6,10],[9,10,11],[13,14,15]]
theorem w1693 : Wins g1693 := branching (S:=[g169,g1425,g419,g1680,g1439,g1672,g1675,g1678]) (c:=[6,0,6,0,0,0,265,0,0,518,777,1033,0,1289,1545,1801,0]) (by decide +kernel) (push w169 (push w1425 (push w419 (push w1680 (push w1439 (push w1672 (push w1675 (push w1678 emptyBook))))))))
def g1694 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1694 : Wins g1694 := branching (S:=[g170,g1391,g1441,g1482,g1602,g1621,g1683,g1670,g1687,g1690,g1692,g1693]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1545,1801,0,2056,2312,2568,2824]) (by decide +kernel) (push w170 (push w1391 (push w1441 (push w1482 (push w1602 (push w1621 (push w1683 (push w1670 (push w1687 (push w1690 (push w1692 (push w1693 emptyBook))))))))))))
def g1695 : Family := [[11,12],[4,8,12,16],[14,15,16]]
theorem w1695 : Wins g1695 := branching (S:=[g5,g62,g35,g37,g10]) (c:=[0,0,0,0,12,0,0,0,12,0,0,12,267,0,524,780,1036]) (by decide +kernel) (push w5 (push w62 (push w35 (push w37 (push w10 emptyBook)))))
def g1696 : Family := [[6,9],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w1696 : Wins g1696 := branching (S:=[g11,g23,g43,g1695,g62,g67,g68,g69]) (c:=[0,0,0,0,9,0,265,0,521,774,0,265,1033,0,1289,1545,1801]) (by decide +kernel) (push w11 (push w23 (push w43 (push w1695 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g1697 : Family := [[10,11,12],[4,8,12]]
theorem w1697 : Wins g1697 := branching (S:=[[],g452]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,260,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g1698 : Family := [[10,11,12],[4,8,12,16],[15,16]]
theorem w1698 : Wins g1698 := branching (S:=[g143,g35,g452,g1697]) (c:=[0,0,0,0,16,0,0,0,16,0,268,268,528,0,0,16,783]) (by decide +kernel) (push w143 (push w35 (push w452 (push w1697 emptyBook))))
def g1699 : Family := [[4,8,16],[15,16]]
theorem w1699 : Wins g1699 := branching (S:=[[],g240]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,0,0,16,271]) (by decide +kernel) (push noGoals (push w240 emptyBook))
def g1700 : Family := [[6,9],[9,10,11,12],[4,8,12]]
theorem w1700 : Wins g1700 := branching (S:=[g457,g22,g763,g1697,g240]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,0,0,0,0]) (by decide +kernel) (push w457 (push w22 (push w763 (push w1697 (push w240 emptyBook)))))
def g1701 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[15,16]]
theorem w1701 : Wins g1701 := branching (S:=[g1401,g67,g1698,g1699,g1700]) (c:=[0,0,0,0,16,0,265,0,16,518,265,265,777,0,0,16,1039]) (by decide +kernel) (push w1401 (push w67 (push w1698 (push w1699 (push w1700 emptyBook)))))
def g1702 : Family := [[10,11,12],[4,8,12,16],[14,16]]
theorem w1702 : Wins g1702 := branching (S:=[g143,g37,g452,g1697]) (c:=[0,0,0,0,16,0,0,0,16,0,268,268,528,0,16,0,782]) (by decide +kernel) (push w143 (push w37 (push w452 (push w1697 emptyBook))))
def g1703 : Family := [[4,8,16],[14,16]]
theorem w1703 : Wins g1703 := branching (S:=[[],g240]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,0,16,0,270]) (by decide +kernel) (push noGoals (push w240 emptyBook))
def g1704 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[14,16]]
theorem w1704 : Wins g1704 := branching (S:=[g1401,g68,g1702,g1703,g1700]) (c:=[0,0,0,0,16,0,265,0,16,518,265,265,777,0,16,0,1038]) (by decide +kernel) (push w1401 (push w68 (push w1702 (push w1703 (push w1700 emptyBook)))))
def g1705 : Family := [[6,9],[0,2,6,10],[9,10,11,12]]
theorem w1705 : Wins g1705 := branching (S:=[g89,g1424,g143,g56,g1434]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,0,0,0,0]) (by decide +kernel) (push w89 (push w1424 (push w143 (push w56 (push w1434 emptyBook)))))
def g1706 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[14,15]]
theorem w1706 : Wins g1706 := branching (S:=[g173,g1488,g1145,g1658,g1672,g1705]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,0,1295,1294,0]) (by decide +kernel) (push w173 (push w1488 (push w1145 (push w1658 (push w1672 (push w1705 emptyBook))))))
def g1707 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1707 : Wins g1707 := branching (S:=[g174,g1398,g1443,g1483,g1604,g1624,g1696,g1673,g1687,g1701,g1704,g1706]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1536,1801,2056,0,2304,2560,2824]) (by decide +kernel) (push w174 (push w1398 (push w1443 (push w1483 (push w1604 (push w1624 (push w1696 (push w1673 (push w1687 (push w1701 (push w1704 (push w1706 emptyBook))))))))))))
def g1708 : Family := [[6,9],[2,6,10],[9,10,11,12],[13,15,16]]
theorem w1708 : Wins g1708 := branching (S:=[g100,g1484,g145,g154,g161,g167,g171,g177,g1238]) (c:=[0,0,6,0,0,0,265,0,0,518,774,1030,1286,1542,0,1798,2054]) (by decide +kernel) (push w100 (push w1484 (push w145 (push w154 (push w161 (push w167 (push w171 (push w177 (push w1238 emptyBook)))))))))
def g1709 : Family := [[11,12],[4,8,12,16],[13,15,16]]
theorem w1709 : Wins g1709 := branching (S:=[g6,g63,g35,g112,g12]) (c:=[0,0,0,0,12,0,0,0,12,0,0,12,267,524,0,780,1036]) (by decide +kernel) (push w6 (push w63 (push w35 (push w112 (push w12 emptyBook)))))
def g1710 : Family := [[6,9],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w1710 : Wins g1710 := branching (S:=[g13,g24,g44,g1709,g63,g67,g72,g73]) (c:=[0,0,0,0,9,0,265,0,521,774,0,265,1033,1289,0,1545,1801]) (by decide +kernel) (push w13 (push w24 (push w44 (push w1709 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g1711 : Family := [[10,11,12],[4,8,12,16],[13,16]]
theorem w1711 : Wins g1711 := branching (S:=[g143,g112,g452,g1697]) (c:=[0,0,0,0,16,0,0,0,16,0,268,268,528,16,0,0,781]) (by decide +kernel) (push w143 (push w112 (push w452 (push w1697 emptyBook))))
def g1712 : Family := [[4,8,16],[13,16]]
theorem w1712 : Wins g1712 := branching (S:=[[],g240]) (c:=[0,0,0,0,16,0,0,0,16,0,0,0,0,16,0,0,269]) (by decide +kernel) (push noGoals (push w240 emptyBook))
def g1713 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[13,16]]
theorem w1713 : Wins g1713 := branching (S:=[g1401,g72,g1711,g1712,g1700]) (c:=[0,0,0,0,16,0,265,0,16,518,265,265,777,16,0,0,1037]) (by decide +kernel) (push w1401 (push w72 (push w1711 (push w1712 (push w1700 emptyBook)))))
def g1714 : Family := [[0,2,10],[13,15]]
theorem w1714 : Wins g1714 := branching (S:=[g12,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1424 emptyBook))
def g1715 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,15]]
theorem w1715 : Wins g1715 := branching (S:=[g1238,g1714,g1147,g1661,g1675,g1705]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1295,0,1293,0]) (by decide +kernel) (push w1238 (push w1714 (push w1147 (push w1661 (push w1675 (push w1705 emptyBook))))))
def g1716 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1716 : Wins g1716 := branching (S:=[g1708,g1407,g1445,g1485,g1607,g1626,g1710,g1676,g1690,g1701,g1713,g1715]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1536,1801,2056,2304,0,2560,2824]) (by decide +kernel) (push w1708 (push w1407 (push w1445 (push w1485 (push w1607 (push w1626 (push w1710 (push w1676 (push w1690 (push w1701 (push w1713 (push w1715 emptyBook))))))))))))
def g1717 : Family := [[11,12],[4,8,12,16],[13,14,16]]
theorem w1717 : Wins g1717 := branching (S:=[g7,g64,g37,g112,g14]) (c:=[0,0,0,0,12,0,0,0,12,0,0,12,267,524,780,0,1036]) (by decide +kernel) (push w7 (push w64 (push w37 (push w112 (push w14 emptyBook)))))
def g1718 : Family := [[6,9],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w1718 : Wins g1718 := branching (S:=[g15,g25,g45,g1717,g64,g68,g72,g76]) (c:=[0,0,0,0,9,0,265,0,521,774,0,265,1033,1289,1545,0,1801]) (by decide +kernel) (push w15 (push w25 (push w45 (push w1717 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g1719 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,14]]
theorem w1719 : Wins g1719 := branching (S:=[g180,g1491,g1019,g1663,g1678,g1705]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1294,1293,0,0]) (by decide +kernel) (push w180 (push w1491 (push w1019 (push w1663 (push w1678 (push w1705 emptyBook))))))
def g1720 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1720 : Wins g1720 := branching (S:=[g181,g1412,g1447,g1486,g1609,g1627,g1718,g1679,g1692,g1704,g1713,g1719]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1536,1801,2056,2304,2560,0,2824]) (by decide +kernel) (push w181 (push w1412 (push w1447 (push w1486 (push w1609 (push w1627 (push w1718 (push w1679 (push w1692 (push w1704 (push w1713 (push w1719 emptyBook))))))))))))
def g1721 : Family := [[6,9],[0,6,10],[9,10,11,12],[13,14,15]]
theorem w1721 : Wins g1721 := branching (S:=[g102,g1272,g147,g156,g163,g169,g173,g1238,g180]) (c:=[6,0,0,0,0,0,265,0,0,518,774,1030,1286,1542,1798,2054,0]) (by decide +kernel) (push w102 (push w1272 (push w147 (push w156 (push w163 (push w169 (push w173 (push w1238 (push w180 emptyBook)))))))))
def g1722 : Family := [[6,9],[0,6,10],[4,10,13]]
theorem w1722 : Wins g1722 := branching (S:=[g92,g117,g1457,g121,g93]) (c:=[6,0,0,0,262,0,521,0,0,6,774,0,0,1030,0,0,0]) (by decide +kernel) (push w92 (push w117 (push w1457 (push w121 (push w93 emptyBook)))))
def g1723 : Family := [[6,9],[2,12]]
theorem w1723 : Wins g1723 := branching (S:=[g127,g137]) (c:=[0,0,12,0,0,0,265,0,0,262,0,0,2,0,0,0,0]) (by decide +kernel) (push w127 (push w137 emptyBook))
def g1724 : Family := [[2,12],[10,11,12],[4,10,13]]
theorem w1724 : Wins g1724 := branching (S:=[g92,g137,g121,g1032]) (c:=[0,0,12,0,266,0,0,0,0,0,524,12,770,266,0,0,0]) (by decide +kernel) (push w92 (push w137 (push w121 (push w1032 emptyBook))))
def g1725 : Family := [[11,12],[4,13]]
theorem w1725 : Wins g1725 := branching (S:=[g128,g121]) (c:=[0,0,0,0,13,0,0,0,0,0,0,268,267,4,0,0,0]) (by decide +kernel) (push w128 (push w121 emptyBook))
def g1726 : Family := [[6,9],[9,11,12],[4,13]]
theorem w1726 : Wins g1726 := branching (S:=[g130,g121,g1725]) (c:=[0,0,0,0,13,0,265,0,0,518,0,265,265,4,0,0,0]) (by decide +kernel) (push w130 (push w121 (push w1725 emptyBook)))
def g1727 : Family := [[6,9],[9,10,11],[4,10,13]]
theorem w1727 : Wins g1727 := branching (S:=[g117,g92,g1032,g121,g93]) (c:=[0,0,0,0,9,0,265,0,0,518,777,265,0,1033,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w1032 (push w121 (push w93 emptyBook)))))
def g1728 : Family := [[6,9],[0,2,6,10],[2,12],[9,10,11,12],[4,10,13]]
theorem w1728 : Wins g1728 := branching (S:=[g133,g1722,g1723,g1461,g1724,g1726,g1533,g1727]) (c:=[2,0,268,0,522,0,777,0,0,1030,1282,1545,1794,522,0,0,0]) (by decide +kernel) (push w133 (push w1722 (push w1723 (push w1461 (push w1724 (push w1726 (push w1533 (push w1727 emptyBook))))))))
def g1729 : Family := [[2,12],[4,10,13],[13,14,15]]
theorem w1729 : Wins g1729 := branching (S:=[g39,g137,g842]) (c:=[0,0,12,0,269,0,0,0,0,0,269,0,2,514,269,269,0]) (by decide +kernel) (push w39 (push w137 (push w842 emptyBook)))
def g1730 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w1730 : Wins g1730 := branching (S:=[g147,g1729,g1666,g999,g419,g1145,g1023,g1019]) (c:=[0,0,7,0,7,0,0,267,0,0,519,775,1031,1287,1551,1799,0]) (by decide +kernel) (push w147 (push w1729 (push w1666 (push w999 (push w419 (push w1145 (push w1023 (push w1019 emptyBook))))))))
def g1731 : Family := [[6,9],[0,2,6],[9,11,12],[13,14,15]]
theorem w1731 : Wins g1731 := branching (S:=[g156,g1487,g1666,g1680,g1658,g1661,g1663]) (c:=[6,0,6,0,0,0,265,0,0,518,0,777,777,1030,1286,1542,0]) (by decide +kernel) (push w156 (push w1487 (push w1666 (push w1680 (push w1658 (push w1661 (push w1663 emptyBook)))))))
def g1732 : Family := [[7,12],[9,10,11,12],[4,7,10,13]]
theorem w1732 : Wins g1732 := branching (S:=[g89,g92,g109,g56,g165]) (c:=[0,0,0,0,7,0,0,268,0,524,775,524,1031,7,0,0,0]) (by decide +kernel) (push w89 (push w92 (push w109 (push w56 (push w165 emptyBook)))))
def g1733 : Family := [[2,7,12],[9,10,11,12],[7,10,13]]
theorem w1733 : Wins g1733 := branching (S:=[g89,g137,g143,g56,g159,g165]) (c:=[0,0,7,0,0,0,0,266,0,519,775,1031,1287,7,0,0,0]) (by decide +kernel) (push w89 (push w137 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1734 : Family := [[2,7,12],[9,11,12],[4,7,13]]
theorem w1734 : Wins g1734 := branching (S:=[g56,g121,g503,g4]) (c:=[0,0,7,0,7,0,0,268,0,524,0,524,775,7,0,0,0]) (by decide +kernel) (push w56 (push w121 (push w503 (push w4 emptyBook))))
def g1735 : Family := [[0,2,6,10],[2,7,12],[4,7,10,13]]
theorem w1735 : Wins g1735 := branching (S:=[g109,g1256,g1434,g92,g503]) (c:=[2,0,263,0,519,0,2,770,0,0,1026,0,2,519,0,0,0]) (by decide +kernel) (push w109 (push w1256 (push w1434 (push w92 (push w503 emptyBook)))))
def g1736 : Family := [[0,2,6,10],[2,7],[4,7,10,13]]
theorem w1736 : Wins g1736 := branching (S:=[g109,g1256,g1434,g92,g503]) (c:=[2,0,263,0,519,0,2,770,0,0,1026,0,0,519,0,0,0]) (by decide +kernel) (push w109 (push w1256 (push w1434 (push w92 (push w503 emptyBook)))))
def g1737 : Family := [[2,7,12],[9,10,11,12],[4,7,10]]
theorem w1737 : Wins g1737 := branching (S:=[g89,g137,g143,g56,g159,g165]) (c:=[0,0,7,0,7,0,0,266,0,519,775,1031,1287,0,0,0,0]) (by decide +kernel) (push w89 (push w137 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1738 : Family := [[6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13]]
theorem w1738 : Wins g1738 := branching (S:=[g178,g1732,g1733,g1490,g133,g1023,g1734,g1735,g1736,g1737]) (c:=[6,0,262,0,518,0,777,1026,0,1286,1542,1801,2057,2310,0,0,0]) (by decide +kernel) (push w178 (push w1732 (push w1733 (push w1490 (push w133 (push w1023 (push w1734 (push w1735 (push w1736 (push w1737 emptyBook))))))))))
def g1739 : Family := [[6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w1739 : Wins g1739 := branching (S:=[g182,g1721,g1448,g1492,g1728,g1730,g1731,g1681,g1693,g1706,g1738,g1719]) (c:=[6,0,263,0,519,0,777,1039,0,1286,1543,1799,2055,2311,2575,2823,0]) (by decide +kernel) (push w182 (push w1721 (push w1448 (push w1492 (push w1728 (push w1730 (push w1731 (push w1681 (push w1693 (push w1706 (push w1738 (push w1719 emptyBook))))))))))))
def g1740 : Family := [[0,8],[5,6,7,8],[6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1740 : Wins g1740 := branching (S:=[g183,g1243,g1449,g1453,g1493,g1588,g1612,g1632,g1668,g1682,g1694,g1707,g1716,g1720,g1739]) (c:=[8,0,262,0,519,775,1033,1289,1536,1798,2054,2311,2567,2823,3079,3335,3592]) (by decide +kernel) (push w183 (push w1243 (push w1449 (push w1453 (push w1493 (push w1588 (push w1612 (push w1632 (push w1668 (push w1682 (push w1694 (push w1707 (push w1716 (push w1720 (push w1739 emptyBook)))))))))))))))
def g1741 : Family := [[0,2],[13,14,15,16]]
theorem w1741 : Wins g1741 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1742 : Family := [[0,2,10],[9,10,11]]
theorem w1742 : Wins g1742 := branching (S:=[[],g4]) (c:=[10,0,10,0,0,0,0,0,0,10,256,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g1743 : Family := [[0,2,10],[9,10,11,12]]
theorem w1743 : Wins g1743 := branching (S:=[[],g56]) (c:=[10,0,10,0,0,0,0,0,0,10,256,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g1744 : Family := [[0,2,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1744 : Wins g1744 := branching (S:=[g1,g1423,g1741,g1742,g1743,g1425]) (c:=[10,0,10,0,0,0,0,0,268,10,524,10,784,1040,1040,1040,1292]) (by decide +kernel) (push w1 (push w1423 (push w1741 (push w1742 (push w1743 (push w1425 emptyBook))))))
def g1745 : Family := [[0,2,6,10],[9,10,11]]
theorem w1745 : Wins g1745 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,10,265,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g1746 : Family := [[0,2,6,10],[9,10,11,12]]
theorem w1746 : Wins g1746 := branching (S:=[[],g56]) (c:=[10,0,10,0,0,0,10,0,0,10,256,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g1747 : Family := [[0,2,6,10],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1747 : Wins g1747 := branching (S:=[g158,g1254,g1423,g1435,g1433,g1745,g1746,g1439]) (c:=[12,0,268,0,0,0,524,0,0,780,1036,780,1296,1552,1552,1552,1804]) (by decide +kernel) (push w158 (push w1254 (push w1423 (push w1435 (push w1433 (push w1745 (push w1746 (push w1439 emptyBook))))))))
def g1748 : Family := [[0,2,6,10],[10,11,12],[8,12,16],[13,14,15,16]]
theorem w1748 : Wins g1748 := branching (S:=[g1,g1435,g1433,g9,g1436,g1437,g1438,g1439]) (c:=[10,0,10,0,0,0,10,0,268,0,524,268,778,1036,1292,1548,1804]) (by decide +kernel) (push w1 (push w1435 (push w1433 (push w9 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1749 : Family := [[0,2,6,10],[9,10,12],[8,12,16],[13,14,15,16]]
theorem w1749 : Wins g1749 := branching (S:=[g1,g1435,g1433,g9,g1436,g1437,g1438,g1439]) (c:=[10,0,10,0,0,0,10,0,268,268,524,0,778,1036,1292,1548,1804]) (by decide +kernel) (push w1 (push w1435 (push w1433 (push w9 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1750 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,14,15,16]]
theorem w1750 : Wins g1750 := branching (S:=[g98,g1435,g1423,g142,g1433,g1436,g1437,g1438,g1439]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1289,1545,1801,2057]) (by decide +kernel) (push w98 (push w1435 (push w1423 (push w142 (push w1433 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook)))))))))
def g1751 : Family := [[0,6,10],[9,10,11,12]]
theorem w1751 : Wins g1751 := branching (S:=[[],g56]) (c:=[10,0,0,0,0,0,10,0,0,10,256,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g1752 : Family := [[0,2,6,10],[9,10,11,12],[8,12,16],[14,15,16]]
theorem w1752 : Wins g1752 := branching (S:=[g186,g1751,g1743,g1746,g1436,g1684,g1745,g1672]) (c:=[16,0,272,0,0,0,528,0,784,1036,1292,1036,1552,0,784,784,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1746 (push w1436 (push w1684 (push w1745 (push w1672 emptyBook))))))))
def g1753 : Family := [[0,2,6,10],[9,10,11,12],[8,12,16],[13,15,16]]
theorem w1753 : Wins g1753 := branching (S:=[g186,g1751,g1743,g1746,g1437,g1688,g1745,g1675]) (c:=[16,0,272,0,0,0,528,0,784,1036,1292,1036,1552,784,0,784,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1746 (push w1437 (push w1688 (push w1745 (push w1675 emptyBook))))))))
def g1754 : Family := [[0,2,6,10],[9,10,11,12],[8,12,16],[13,14,16]]
theorem w1754 : Wins g1754 := branching (S:=[g186,g1751,g1743,g1746,g1438,g1691,g1745,g1678]) (c:=[16,0,272,0,0,0,528,0,784,1036,1292,1036,1552,784,784,0,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1746 (push w1438 (push w1691 (push w1745 (push w1678 emptyBook))))))))
def g1755 : Family := [[3,6,9],[0,2,6,10],[9,10,11,12]]
theorem w1755 : Wins g1755 := branching (S:=[g89,g1424,g143,g56,g1434]) (c:=[6,0,6,6,0,0,265,0,0,518,774,1033,1033,0,0,0,0]) (by decide +kernel) (push w89 (push w1424 (push w143 (push w56 (push w1434 emptyBook)))))
def g1756 : Family := [[3,6,9],[0,2,6,10],[9,10,11,12],[13,14,15]]
theorem w1756 : Wins g1756 := branching (S:=[g102,g1425,g147,g156,g1439,g1755]) (c:=[6,0,6,6,0,0,265,0,0,518,774,1033,1033,1294,1293,1293,0]) (by decide +kernel) (push w102 (push w1425 (push w147 (push w156 (push w1439 (push w1755 emptyBook))))))
def g1757 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1757 : Wins g1757 := branching (S:=[g189,g1277,g1450,g1744,g1747,g1748,g1259,g1749,g1750,g1752,g1753,g1754,g1756]) (c:=[3,0,256,520,0,0,771,0,1027,1283,1536,1795,2056,2307,2563,2819,3080]) (by decide +kernel) (push w189 (push w1277 (push w1450 (push w1744 (push w1747 (push w1748 (push w1259 (push w1749 (push w1750 (push w1752 (push w1753 (push w1754 (push w1756 emptyBook)))))))))))))
def g1758 : Family := [[2,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1758 : Wins g1758 := branching (S:=[g1,g2,g8,g9,g11,g13,g15,g16]) (c:=[0,0,10,0,0,0,0,0,266,10,514,10,778,1034,1290,1546,1802]) (by decide +kernel) (push w1 (push w2 (push w8 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1759 : Family := [[0,2,10],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1759 : Wins g1759 := branching (S:=[g2,g1423,g1741,g1742,g1743,g1425]) (c:=[10,0,10,0,0,0,0,0,0,268,524,268,784,1040,1040,1040,1292]) (by decide +kernel) (push w2 (push w1423 (push w1741 (push w1742 (push w1743 (push w1425 emptyBook))))))
def g1760 : Family := [[0,2,10],[10,11,12],[8,12,16],[13,14,15,16]]
theorem w1760 : Wins g1760 := branching (S:=[g1,g1423,g1741,g9,g11,g13,g15,g1425]) (c:=[10,0,10,0,0,0,0,0,268,0,524,10,778,1034,1290,1546,1804]) (by decide +kernel) (push w1 (push w1423 (push w1741 (push w9 (push w11 (push w13 (push w15 (push w1425 emptyBook))))))))
def g1761 : Family := [[3,9],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w1761 : Wins g1761 := branching (S:=[g1,g2,g968,g9,g11,g13,g15,g16]) (c:=[0,0,0,9,0,0,0,0,265,515,0,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w1 (push w2 (push w968 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1762 : Family := [[0,2,10],[9,10,12],[8,12,16],[13,14,15,16]]
theorem w1762 : Wins g1762 := branching (S:=[g1,g1423,g1741,g9,g11,g13,g15,g1425]) (c:=[10,0,10,0,0,0,0,0,268,10,524,0,778,1034,1290,1546,1804]) (by decide +kernel) (push w1 (push w1423 (push w1741 (push w9 (push w11 (push w13 (push w15 (push w1425 emptyBook))))))))
def g1763 : Family := [[0,2]]
theorem w1763 : Wins g1763 := branching (S:=[[]]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1764 : Family := [[0,2],[9,11]]
theorem w1764 : Wins g1764 := branching (S:=[g4,g1763]) (c:=[2,0,0,0,0,0,0,0,0,267,0,265,0,0,0,0,0]) (by decide +kernel) (push w4 (push w1763 emptyBook))
def g1765 : Family := [[0,2,10],[9,10,11],[13,14,15]]
theorem w1765 : Wins g1765 := branching (S:=[g0,g54,g10,g12,g14]) (c:=[10,0,10,0,0,0,0,0,0,10,256,10,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w54 (push w10 (push w12 (push w14 emptyBook)))))
def g1766 : Family := [[0,2,10],[9,10,11],[8,16],[13,14,15,16]]
theorem w1766 : Wins g1766 := branching (S:=[g9,g1742,g1764,g1765]) (c:=[10,0,10,0,0,0,0,0,272,10,528,10,0,272,272,272,776]) (by decide +kernel) (push w9 (push w1742 (push w1764 (push w1765 emptyBook))))
def g1767 : Family := [[0,2],[14,15,16]]
theorem w1767 : Wins g1767 := branching (S:=[g5,g35,g37,g10]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1768 : Family := [[0,2,10],[9,10,11,12],[8,12,16],[14,15,16]]
theorem w1768 : Wins g1768 := branching (S:=[g11,g1743,g1767,g1742,g1488]) (c:=[10,0,10,0,0,0,0,0,272,10,524,10,784,0,272,272,1036]) (by decide +kernel) (push w11 (push w1743 (push w1767 (push w1742 (push w1488 emptyBook)))))
def g1769 : Family := [[0,2],[13,15,16]]
theorem w1769 : Wins g1769 := branching (S:=[g6,g35,g112,g12]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,0,512,768]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1770 : Family := [[0,2,10],[9,10,11,12],[8,12,16],[13,15,16]]
theorem w1770 : Wins g1770 := branching (S:=[g13,g1743,g1769,g1742,g1714]) (c:=[10,0,10,0,0,0,0,0,272,10,524,10,784,272,0,272,1036]) (by decide +kernel) (push w13 (push w1743 (push w1769 (push w1742 (push w1714 emptyBook)))))
def g1771 : Family := [[0,2],[13,14,16]]
theorem w1771 : Wins g1771 := branching (S:=[g7,g37,g112,g14]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,512,0,768]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1772 : Family := [[0,2,10],[9,10,11,12],[8,12,16],[13,14,16]]
theorem w1772 : Wins g1772 := branching (S:=[g15,g1743,g1771,g1742,g1491]) (c:=[10,0,10,0,0,0,0,0,272,10,524,10,784,272,272,0,1036]) (by decide +kernel) (push w15 (push w1743 (push w1771 (push w1742 (push w1491 emptyBook)))))
def g1773 : Family := [[0,2,10],[9,10,11,12],[8,12],[13,14,15]]
theorem w1773 : Wins g1773 := branching (S:=[g16,g1425,g1487,g1765,g1488,g1714,g1491]) (c:=[10,0,10,0,0,0,0,0,268,268,524,268,776,1036,1292,1548,0]) (by decide +kernel) (push w16 (push w1425 (push w1487 (push w1765 (push w1488 (push w1714 (push w1491 emptyBook)))))))
def g1774 : Family := [[0,3,8],[3,9],[0,2,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1774 : Wins g1774 := branching (S:=[g1758,g1246,g1426,g1759,g1760,g1761,g1762,g1766,g1768,g1770,g1772,g1773]) (c:=[3,0,256,521,0,0,0,0,771,1027,1280,1539,1795,2051,2307,2563,2819]) (by decide +kernel) (push w1758 (push w1246 (push w1426 (push w1759 (push w1760 (push w1761 (push w1762 (push w1766 (push w1768 (push w1770 (push w1772 (push w1773 emptyBook))))))))))))
def g1775 : Family := [[5,6,8],[2,6]]
theorem w1775 : Wins g1775 := branching (S:=[[],g262]) (c:=[0,0,6,0,0,6,258,0,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g1776 : Family := [[5,6,8],[2,6,10],[10,13],[13,14,15,16]]
theorem w1776 : Wins g1776 := branching (S:=[g30,g202,g28,g1775,g34,g197,g198,g199]) (c:=[0,0,10,0,0,262,522,0,262,0,781,0,0,1034,1290,1546,1802]) (by decide +kernel) (push w30 (push w202 (push w28 (push w1775 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g1777 : Family := [[0,8],[10,13]]
theorem w1777 : Wins g1777 := branching (S:=[g117,g1218]) (c:=[8,0,0,0,0,0,0,0,0,0,269,0,0,266,0,0,0]) (by decide +kernel) (push w117 (push w1218 emptyBook))
def g1778 : Family := [[0,8],[10,13],[13,14,16]]
theorem w1778 : Wins g1778 := branching (S:=[g119,g1218,g1636]) (c:=[8,0,0,0,0,0,0,0,0,0,269,0,0,522,269,0,269]) (by decide +kernel) (push w119 (push w1218 (push w1636 emptyBook)))
def g1779 : Family := [[0,8],[10,13],[11,15],[13,14,15,16]]
theorem w1779 : Wins g1779 := branching (S:=[g120,g1219,g1777,g1637,g1778]) (c:=[8,0,0,0,0,0,0,0,0,0,269,527,0,778,269,1035,269]) (by decide +kernel) (push w120 (push w1219 (push w1777 (push w1637 (push w1778 emptyBook)))))
def g1780 : Family := [[0,3,8],[10,13],[3,11,15],[13,14,15,16]]
theorem w1780 : Wins g1780 := branching (S:=[g202,g1219,g1316,g1321,g119]) (c:=[3,0,0,269,0,0,0,0,3,0,525,3,0,778,525,1027,525]) (by decide +kernel) (push w202 (push w1219 (push w1316 (push w1321 (push w119 emptyBook)))))
def g1781 : Family := [[0,2,10],[10,13],[13,14,15,16]]
theorem w1781 : Wins g1781 := branching (S:=[g3,g1763,g5,g6,g7,g0]) (c:=[10,0,10,0,0,0,0,0,0,0,269,0,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w1763 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1782 : Family := [[5,8],[0,2]]
theorem w1782 : Wins g1782 := branching (S:=[g262,g1763]) (c:=[2,0,0,0,0,264,0,0,261,0,0,0,0,0,0,0,0]) (by decide +kernel) (push w262 (push w1763 emptyBook))
def g1783 : Family := [[5,8],[0,2,10],[10,13],[13,14,15,16]]
theorem w1783 : Wins g1783 := branching (S:=[g28,g1781,g1782,g596,g321,g325,g327]) (c:=[10,0,10,0,0,264,0,0,261,0,525,0,0,778,1034,1290,1546]) (by decide +kernel) (push w28 (push w1781 (push w1782 (push w596 (push w321 (push w325 (push w327 emptyBook)))))))
def g1784 : Family := [[5,6],[0,2,6]]
theorem w1784 : Wins g1784 := branching (S:=[[],g1763]) (c:=[6,0,6,0,0,6,261,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1763 emptyBook))
def g1785 : Family := [[5,6],[0,2,6,10]]
theorem w1785 : Wins g1785 := branching (S:=[[],g1424]) (c:=[6,0,6,0,0,6,261,0,0,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1424 emptyBook))
def g1786 : Family := [[5,6],[0,2,6,10],[10,13],[13,14,15,16]]
theorem w1786 : Wins g1786 := branching (S:=[g202,g1781,g1784,g315,g1785]) (c:=[6,0,6,0,0,6,261,0,0,0,525,0,0,778,1037,1037,1037]) (by decide +kernel) (push w202 (push w1781 (push w1784 (push w315 (push w1785 emptyBook)))))
def g1787 : Family := [[5,6,8],[0,2,6]]
theorem w1787 : Wins g1787 := branching (S:=[[],g262]) (c:=[6,0,6,0,0,6,256,0,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g1788 : Family := [[5,6,8],[0,2,6,10]]
theorem w1788 : Wins g1788 := branching (S:=[[],g1424]) (c:=[6,0,6,0,0,6,261,0,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1424 emptyBook))
def g1789 : Family := [[5,6,8],[0,2,6,10],[10,13],[13,14,15,16]]
theorem w1789 : Wins g1789 := branching (S:=[g30,g202,g28,g1787,g34,g1788]) (c:=[10,0,10,0,0,262,522,0,262,0,781,0,0,1034,1293,1293,1293]) (by decide +kernel) (push w30 (push w202 (push w28 (push w1787 (push w34 (push w1788 emptyBook))))))
def g1790 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6],[3,11,15]]
theorem w1790 : Wins g1790 := branching (S:=[g1775,g1316,g1219,g1782,g1784,g1787]) (c:=[3,0,262,518,0,262,771,0,1027,1283,0,1283,0,0,0,1283,0]) (by decide +kernel) (push w1775 (push w1316 (push w1219 (push w1782 (push w1784 (push w1787 emptyBook))))))
def g1791 : Family := [[0,3,8],[5,6,8],[3,6,9],[3,11,15],[14,15,16]]
theorem w1791 : Wins g1791 := branching (S:=[g34,g1637,g611,g596,g315,g317,g318,g319]) (c:=[3,0,0,262,0,515,771,0,1027,3,0,3,0,0,1283,1539,1795]) (by decide +kernel) (push w34 (push w1637 (push w611 (push w596 (push w315 (push w317 (push w318 (push w319 emptyBook))))))))
def g1792 : Family := [[6,8],[0,2,6,10]]
theorem w1792 : Wins g1792 := branching (S:=[[],g1424]) (c:=[6,0,6,0,0,0,264,0,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1424 emptyBook))
def g1793 : Family := [[5,6,8],[0,2,6,10],[10,13],[13,15,16]]
theorem w1793 : Wins g1793 := branching (S:=[g197,g1792,g321,g1785,g1787,g317,g1788]) (c:=[10,0,10,0,0,269,522,0,781,0,1037,0,0,1290,0,1549,1549]) (by decide +kernel) (push w197 (push w1792 (push w321 (push w1785 (push w1787 (push w317 (push w1788 emptyBook)))))))
def g1794 : Family := [[5,6,8],[0,2,6,10],[10,13],[13,14,16]]
theorem w1794 : Wins g1794 := branching (S:=[g198,g1792,g325,g1785,g1787,g318,g1788]) (c:=[10,0,10,0,0,269,522,0,781,0,1037,0,0,1290,1549,0,1549]) (by decide +kernel) (push w198 (push w1792 (push w325 (push w1785 (push w1787 (push w318 (push w1788 emptyBook)))))))
def g1795 : Family := [[5,6,8],[0,2,6,10],[10,13],[13,14,15]]
theorem w1795 : Wins g1795 := branching (S:=[g199,g1792,g327,g1785,g1787,g319,g1788]) (c:=[10,0,10,0,0,269,522,0,781,0,1037,0,0,1290,1549,1549,0]) (by decide +kernel) (push w199 (push w1792 (push w327 (push w1785 (push w1787 (push w319 (push w1788 emptyBook)))))))
def g1796 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6,10],[10,13],[3,11,15],[13,14,15,16]]
theorem w1796 : Wins g1796 := branching (S:=[g1776,g1315,g1779,g1780,g1783,g1786,g1789,g1790,g1791,g1793,g1794,g1795]) (c:=[3,0,259,518,0,774,1027,0,1283,1539,1805,1539,0,2058,2307,2563,2819]) (by decide +kernel) (push w1776 (push w1315 (push w1779 (push w1780 (push w1783 (push w1786 (push w1789 (push w1790 (push w1791 (push w1793 (push w1794 (push w1795 emptyBook))))))))))))
def g1797 : Family := [[2,6,10],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1797 : Wins g1797 := branching (S:=[g2,g158,g184,g185,g186,g188]) (c:=[0,0,10,0,0,0,10,0,0,268,524,268,784,1040,1040,1040,1292]) (by decide +kernel) (push w2 (push w158 (push w184 (push w185 (push w186 (push w188 emptyBook))))))
def g1798 : Family := [[0,2,6,10],[10,11]]
theorem w1798 : Wins g1798 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,0,267,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g1799 : Family := [[0,2,6,10],[10,11,12],[12,16],[13,14,15,16]]
theorem w1799 : Wins g1799 := branching (S:=[g158,g1254,g1423,g1433,g1435,g1798,g1436,g1437,g1438,g1439]) (c:=[12,0,268,0,0,0,524,0,0,0,780,1036,1296,1548,1804,2060,2316]) (by decide +kernel) (push w158 (push w1254 (push w1423 (push w1433 (push w1435 (push w1798 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))))
end StripBook.Higher.Jagged.Sharp
