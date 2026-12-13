import X08
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g1800 : Family := [[3,6,9],[9,11]]
theorem w1800 : Wins g1800 := branching (S:=[[],g1286]) (c:=[0,0,0,9,0,0,9,0,0,267,0,9,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1286 emptyBook))
def g1801 : Family := [[3,6,9],[14,15,16]]
theorem w1801 : Wins g1801 := branching (S:=[g5,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w1251 emptyBook))
def g1802 : Family := [[3,6,9],[13,15,16]]
theorem w1802 : Wins g1802 := branching (S:=[g6,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w1251 emptyBook))
def g1803 : Family := [[3,6,9],[13,14,16]]
theorem w1803 : Wins g1803 := branching (S:=[g7,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w1251 emptyBook))
def g1804 : Family := [[3,6,9],[9,11,12],[12,16],[13,14,15,16]]
theorem w1804 : Wins g1804 := branching (S:=[g2,g1247,g1248,g1800,g1801,g1802,g1803,g1252]) (c:=[0,0,0,9,0,0,9,0,0,268,0,524,784,1036,1292,1548,1804]) (by decide +kernel) (push w2 (push w1247 (push w1248 (push w1800 (push w1801 (push w1802 (push w1803 (push w1252 emptyBook))))))))
def g1805 : Family := [[0,2,6,10],[9,10]]
theorem w1805 : Wins g1805 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,10,265,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g1806 : Family := [[0,2,6,10],[9,10,12],[12,16],[13,14,15,16]]
theorem w1806 : Wins g1806 := branching (S:=[g158,g1254,g1423,g1435,g1433,g1805,g1436,g1437,g1438,g1439]) (c:=[12,0,268,0,0,0,524,0,0,780,1036,0,1296,1548,1804,2060,2316]) (by decide +kernel) (push w158 (push w1254 (push w1423 (push w1435 (push w1433 (push w1805 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))))
def g1807 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11]]
theorem w1807 : Wins g1807 := branching (S:=[g185,g1249,g1428,g1742,g1798,g1800,g1805]) (c:=[3,0,256,512,0,0,771,0,0,1027,1280,1539,0,0,0,0,0]) (by decide +kernel) (push w185 (push w1249 (push w1428 (push w1742 (push w1798 (push w1800 (push w1805 emptyBook)))))))
def g1808 : Family := [[0,2,6,10],[9,10,11,12],[12,16],[14,15,16]]
theorem w1808 : Wins g1808 := branching (S:=[g186,g1751,g1743,g1436,g1684,g1745,g1746,g1672]) (c:=[16,0,272,0,0,0,528,0,0,780,1036,780,1296,0,1552,1552,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1436 (push w1684 (push w1745 (push w1746 (push w1672 emptyBook))))))))
def g1809 : Family := [[0,2,6,10],[9,10,11,12],[12,16],[13,15,16]]
theorem w1809 : Wins g1809 := branching (S:=[g186,g1751,g1743,g1437,g1688,g1745,g1746,g1675]) (c:=[16,0,272,0,0,0,528,0,0,780,1036,780,1296,1552,0,1552,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1437 (push w1688 (push w1745 (push w1746 (push w1675 emptyBook))))))))
def g1810 : Family := [[0,2,6,10],[9,10,11,12],[12,16],[13,14,16]]
theorem w1810 : Wins g1810 := branching (S:=[g186,g1751,g1743,g1438,g1691,g1745,g1746,g1678]) (c:=[16,0,272,0,0,0,528,0,0,780,1036,780,1296,1552,1552,0,1804]) (by decide +kernel) (push w186 (push w1751 (push w1743 (push w1438 (push w1691 (push w1745 (push w1746 (push w1678 emptyBook))))))))
def g1811 : Family := [[0,3],[3,6,9],[0,2,6,10],[13,14,15]]
theorem w1811 : Wins g1811 := branching (S:=[g188,g1252,g1429,g1425,g1439,g1672,g1675,g1678]) (c:=[3,0,256,512,0,0,771,0,0,1027,256,0,0,1283,1539,1795,0]) (by decide +kernel) (push w188 (push w1252 (push w1429 (push w1425 (push w1439 (push w1672 (push w1675 (push w1678 emptyBook))))))))
def g1812 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1812 : Wins g1812 := branching (S:=[g1797,g1253,g1430,g1759,g1799,g1804,g1806,g1807,g1808,g1809,g1810,g1811]) (c:=[3,0,256,512,0,0,771,0,0,1027,1280,1539,1808,2051,2307,2563,2828]) (by decide +kernel) (push w1797 (push w1253 (push w1430 (push w1759 (push w1799 (push w1804 (push w1806 (push w1807 (push w1808 (push w1809 (push w1810 (push w1811 emptyBook))))))))))))
def g1813 : Family := [[5,6,7,8],[0,6,10],[7,10,13],[13,14,15,16]]
theorem w1813 : Wins g1813 := branching (S:=[g49,g201,g264,g30,g52,g209,g210,g211,g50]) (c:=[10,0,0,0,0,262,522,778,262,0,1030,0,0,1290,1546,1802,2058]) (by decide +kernel) (push w49 (push w201 (push w264 (push w30 (push w52 (push w209 (push w210 (push w211 (push w50 emptyBook)))))))))
def g1814 : Family := [[5,6,7],[0,2,6,10],[7,10,13],[13,14,15,16]]
theorem w1814 : Wins g1814 := branching (S:=[g201,g1435,g1423,g202,g1433,g1436,g1437,g1438,g1439]) (c:=[6,0,6,0,0,263,519,774,0,0,1031,0,0,1287,1543,1799,2055]) (by decide +kernel) (push w201 (push w1435 (push w1423 (push w202 (push w1433 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook)))))))))
def g1815 : Family := [[5,6,7,8],[0,2,6]]
theorem w1815 : Wins g1815 := branching (S:=[[],g80]) (c:=[6,0,6,0,0,6,256,6,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g1816 : Family := [[5,6,7,8],[0,2,6],[7,13],[13,14,15,16]]
theorem w1816 : Wins g1816 := branching (S:=[g52,g1433,g1741,g1787,g1684,g1815]) (c:=[6,0,6,0,0,263,519,781,263,0,0,0,0,1031,1293,1293,1293]) (by decide +kernel) (push w52 (push w1433 (push w1741 (push w1787 (push w1684 (push w1815 emptyBook))))))
def g1817 : Family := [[5,6,7,8],[0,2,6,10]]
theorem w1817 : Wins g1817 := branching (S:=[[],g80]) (c:=[6,0,6,0,0,6,256,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g1818 : Family := [[5,6,7,8],[0,2,6,10],[7,10,13],[13,14,15,16]]
theorem w1818 : Wins g1818 := branching (S:=[g49,g1435,g1423,g30,g1433,g1436,g1817]) (c:=[10,0,10,0,0,263,519,778,263,0,1031,0,0,1287,1549,1549,1549]) (by decide +kernel) (push w49 (push w1435 (push w1423 (push w30 (push w1433 (push w1436 (push w1817 emptyBook)))))))
def g1819 : Family := [[0,2,6],[8,16],[13,14,15,16]]
theorem w1819 : Wins g1819 := branching (S:=[g213,g1354,g1763,g1671,g1680]) (c:=[16,0,272,0,0,0,528,0,784,0,0,0,0,784,784,784,1032]) (by decide +kernel) (push w213 (push w1354 (push w1763 (push w1671 (push w1680 emptyBook)))))
def g1820 : Family := [[0,2,6,10],[10,11],[13,14,15]]
theorem w1820 : Wins g1820 := branching (S:=[g0,g1680,g10,g12,g14]) (c:=[10,0,10,0,0,0,10,0,0,0,267,10,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w1680 (push w10 (push w12 (push w14 emptyBook)))))
def g1821 : Family := [[0,2,6,10],[10,11],[8,16],[13,14,15,16]]
theorem w1821 : Wins g1821 := branching (S:=[g9,g1798,g1819,g1820]) (c:=[10,0,10,0,0,0,10,0,272,0,523,10,0,272,272,272,776]) (by decide +kernel) (push w9 (push w1798 (push w1819 (push w1820 emptyBook))))
def g1822 : Family := [[0,2,6,10],[10,11,12]]
theorem w1822 : Wins g1822 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,0,267,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g1823 : Family := [[0,2,6,10],[10,11,12],[8,12,16],[14,15,16]]
theorem w1823 : Wins g1823 := branching (S:=[g11,g1436,g1684,g1798,g1822,g1672]) (c:=[10,0,10,0,0,0,10,0,268,0,524,268,784,0,1040,1040,1292]) (by decide +kernel) (push w11 (push w1436 (push w1684 (push w1798 (push w1822 (push w1672 emptyBook))))))
def g1824 : Family := [[5,6,7,8],[0,2,6,10],[7,10,13],[13,15,16]]
theorem w1824 : Wins g1824 := branching (S:=[g210,g1437,g1444,g1788,g1815,g1685,g1817]) (c:=[10,0,10,0,0,263,519,781,263,0,1037,0,0,1287,0,1549,1549]) (by decide +kernel) (push w210 (push w1437 (push w1444 (push w1788 (push w1815 (push w1685 (push w1817 emptyBook)))))))
def g1825 : Family := [[5,6,7,8],[0,2,6,10],[7,10,13],[13,14,16]]
theorem w1825 : Wins g1825 := branching (S:=[g211,g1438,g1446,g1788,g1815,g1686,g1817]) (c:=[10,0,10,0,0,263,519,781,263,0,1037,0,0,1287,1549,0,1549]) (by decide +kernel) (push w211 (push w1438 (push w1446 (push w1788 (push w1815 (push w1686 (push w1817 emptyBook)))))))
def g1826 : Family := [[5,6,7,8],[0,2,6,10],[7,10,13],[13,14,15]]
theorem w1826 : Wins g1826 := branching (S:=[g50,g1439,g1425,g1788,g1815,g1672,g1817]) (c:=[10,0,10,0,0,263,519,781,263,0,1037,0,0,1287,1549,1549,0]) (by decide +kernel) (push w50 (push w1439 (push w1425 (push w1788 (push w1815 (push w1672 (push w1817 emptyBook)))))))
def g1827 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[7,10,13],[8,12,16],[13,14,15,16]]
theorem w1827 : Wins g1827 := branching (S:=[g212,g1813,g1748,g1760,g1789,g1814,g1816,g1818,g1821,g1823,g1824,g1825,g1826]) (c:=[10,0,268,0,0,519,775,1036,1292,0,1548,1804,2055,2311,2572,2828,3084]) (by decide +kernel) (push w212 (push w1813 (push w1748 (push w1760 (push w1789 (push w1814 (push w1816 (push w1818 (push w1821 (push w1823 (push w1824 (push w1825 (push w1826 emptyBook)))))))))))))
def g1828 : Family := [[0,2,6],[11,12],[8,12,16],[13,14,15,16]]
theorem w1828 : Wins g1828 := branching (S:=[g184,g1255,g1741,g1433,g1819,g1684,g1688,g1691,g1680]) (c:=[12,0,268,0,0,0,524,0,780,0,0,780,1035,1292,1548,1804,2060]) (by decide +kernel) (push w184 (push w1255 (push w1741 (push w1433 (push w1819 (push w1684 (push w1688 (push w1691 (push w1680 emptyBook)))))))))
def g1829 : Family := [[0,3,8],[0,2,6],[8,12,16],[13,14,15,16]]
theorem w1829 : Wins g1829 := branching (S:=[g184,g1,g2,g1433,g11,g13,g15,g1680]) (c:=[8,0,256,256,0,0,256,0,512,0,0,0,776,1024,1280,1536,1800]) (by decide +kernel) (push w184 (push w1 (push w2 (push w1433 (push w11 (push w13 (push w15 (push w1680 emptyBook))))))))
def g1830 : Family := [[3,6],[0,2,6],[13,14,15,16]]
theorem w1830 : Wins g1830 := branching (S:=[g3,g1741,g5,g6,g7,g0]) (c:=[6,0,6,6,0,0,259,0,0,0,0,0,0,518,774,1030,1286]) (by decide +kernel) (push w3 (push w1741 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1831 : Family := [[3,6,9],[0,2,6],[9,11],[13,14,15,16]]
theorem w1831 : Wins g1831 := branching (S:=[g152,g1433,g1741,g1830,g1684,g1688,g1691,g1680]) (c:=[6,0,6,265,0,0,521,0,0,779,0,265,0,1033,1289,1545,1801]) (by decide +kernel) (push w152 (push w1433 (push w1741 (push w1830 (push w1684 (push w1688 (push w1691 (push w1680 emptyBook))))))))
def g1832 : Family := [[3,6,9],[9,11,12],[8,12,16],[14,15,16]]
theorem w1832 : Wins g1832 := branching (S:=[g11,g1801,g1263,g643,g1373,g1264]) (c:=[0,0,0,9,0,0,9,0,268,524,0,9,777,0,1040,1040,1292]) (by decide +kernel) (push w11 (push w1801 (push w1263 (push w643 (push w1373 (push w1264 emptyBook))))))
def g1833 : Family := [[8,16],[13,15,16]]
theorem w1833 : Wins g1833 := branching (S:=[[],g12]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,0,16,0,16,264]) (by decide +kernel) (push noGoals (push w12 emptyBook))
def g1834 : Family := [[3,6,9],[9,11,12],[8,12,16],[13,15,16]]
theorem w1834 : Wins g1834 := branching (S:=[g13,g1802,g1266,g1833,g1373,g1267]) (c:=[0,0,0,9,0,0,9,0,268,524,0,9,777,1040,0,1040,1292]) (by decide +kernel) (push w13 (push w1802 (push w1266 (push w1833 (push w1373 (push w1267 emptyBook))))))
def g1835 : Family := [[8,16],[13,14,16]]
theorem w1835 : Wins g1835 := branching (S:=[[],g14]) (c:=[0,0,0,0,0,0,0,0,16,0,0,0,0,16,16,0,264]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g1836 : Family := [[3,6,9],[9,11,12],[8,12,16],[13,14,16]]
theorem w1836 : Wins g1836 := branching (S:=[g15,g1803,g1269,g1835,g1373,g1270]) (c:=[0,0,0,9,0,0,9,0,268,524,0,9,777,1040,1040,0,1292]) (by decide +kernel) (push w15 (push w1803 (push w1269 (push w1835 (push w1373 (push w1270 emptyBook))))))
def g1837 : Family := [[3,6,9],[0,2,6],[9,11,12],[13,14,15]]
theorem w1837 : Wins g1837 := branching (S:=[g156,g1487,g1666,g1680,g1658,g1661,g1663]) (c:=[6,0,6,6,0,0,265,0,0,518,0,777,777,1030,1286,1542,0]) (by decide +kernel) (push w156 (push w1487 (push w1666 (push w1680 (push w1658 (push w1661 (push w1663 emptyBook)))))))
def g1838 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w1838 : Wins g1838 := branching (S:=[g219,g1259,g1432,g1761,g1804,g1828,g1829,g1831,g1832,g1834,g1836,g1837]) (c:=[3,0,256,512,0,0,768,0,1024,1283,0,1545,1800,2048,2304,2560,2824]) (by decide +kernel) (push w219 (push w1259 (push w1432 (push w1761 (push w1804 (push w1828 (push w1829 (push w1831 (push w1832 (push w1834 (push w1836 (push w1837 emptyBook))))))))))))
def g1839 : Family := [[2,6,10],[9,10,12],[8,12,16],[13,14,15,16]]
theorem w1839 : Wins g1839 := branching (S:=[g1,g158,g184,g9,g11,g13,g15,g188]) (c:=[0,0,10,0,0,0,10,0,268,10,524,0,778,1034,1290,1546,1804]) (by decide +kernel) (push w1 (push w158 (push w184 (push w9 (push w11 (push w13 (push w15 (push w188 emptyBook))))))))
def g1840 : Family := [[0,2,6,10],[10,12],[8,12,16],[13,14,15,16]]
theorem w1840 : Wins g1840 := branching (S:=[g1,g1435,g1433,g9,g1436,g1437,g1438,g1439]) (c:=[10,0,10,0,0,0,10,0,268,0,524,0,778,1036,1292,1548,1804]) (by decide +kernel) (push w1 (push w1435 (push w1433 (push w9 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1841 : Family := [[3,6,9],[0,2,6,10],[9,10],[13,14,15,16]]
theorem w1841 : Wins g1841 := branching (S:=[g158,g1254,g1435,g1423,g1247,g1433,g1436,g1437,g1438,g1439]) (c:=[9,0,265,521,0,0,777,0,0,1034,1289,0,0,1545,1801,2057,2313]) (by decide +kernel) (push w158 (push w1254 (push w1435 (push w1423 (push w1247 (push w1433 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))))
def g1842 : Family := [[0,2,6,10],[9,10,12]]
theorem w1842 : Wins g1842 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,10,265,0,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g1843 : Family := [[0,2,6,10],[9,10,12],[8,12,16],[14,15,16]]
theorem w1843 : Wins g1843 := branching (S:=[g11,g1436,g1684,g1805,g1842,g1672]) (c:=[10,0,10,0,0,0,10,0,268,268,524,0,784,0,1040,1040,1292]) (by decide +kernel) (push w11 (push w1436 (push w1684 (push w1805 (push w1842 (push w1672 emptyBook))))))
def g1844 : Family := [[0,2,6,10],[9,10,12],[8,12,16],[13,15,16]]
theorem w1844 : Wins g1844 := branching (S:=[g13,g1437,g1688,g1805,g1842,g1675]) (c:=[10,0,10,0,0,0,10,0,268,268,524,0,784,1040,0,1040,1292]) (by decide +kernel) (push w13 (push w1437 (push w1688 (push w1805 (push w1842 (push w1675 emptyBook))))))
def g1845 : Family := [[0,2,6,10],[9,10,12],[8,12,16],[13,14,16]]
theorem w1845 : Wins g1845 := branching (S:=[g15,g1438,g1691,g1805,g1842,g1678]) (c:=[10,0,10,0,0,0,10,0,268,268,524,0,784,1040,1040,0,1292]) (by decide +kernel) (push w15 (push w1438 (push w1691 (push w1805 (push w1842 (push w1678 emptyBook))))))
def g1846 : Family := [[3,6,9],[0,2,6,10],[9,10,12],[13,14,15]]
theorem w1846 : Wins g1846 := branching (S:=[g163,g1439,g1425,g999,g1680,g1672,g1675,g1678]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,0,265,1289,1545,1801,0]) (by decide +kernel) (push w163 (push w1439 (push w1425 (push w999 (push w1680 (push w1672 (push w1675 (push w1678 emptyBook))))))))
def g1847 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[8,12,16],[13,14,15,16]]
theorem w1847 : Wins g1847 := branching (S:=[g1839,g1260,g1440,g1762,g1806,g1840,g1829,g1841,g1843,g1844,g1845,g1846]) (c:=[3,0,256,520,0,0,771,0,1027,1283,1545,0,1800,2051,2307,2563,2824]) (by decide +kernel) (push w1839 (push w1260 (push w1440 (push w1762 (push w1806 (push w1840 (push w1829 (push w1841 (push w1843 (push w1844 (push w1845 (push w1846 emptyBook))))))))))))
def g1848 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[14,15,16]]
theorem w1848 : Wins g1848 := branching (S:=[g166,g1436,g1442,g1010,g1684,g1685,g1686,g1672]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,0,1289,1545,1801]) (by decide +kernel) (push w166 (push w1436 (push w1442 (push w1010 (push w1684 (push w1685 (push w1686 (push w1672 emptyBook))))))))
def g1849 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,15,16]]
theorem w1849 : Wins g1849 := branching (S:=[g167,g1437,g1444,g1014,g1688,g1685,g1689,g1675]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1289,0,1545,1801]) (by decide +kernel) (push w167 (push w1437 (push w1444 (push w1014 (push w1688 (push w1685 (push w1689 (push w1675 emptyBook))))))))
def g1850 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,14,16]]
theorem w1850 : Wins g1850 := branching (S:=[g168,g1438,g1446,g1018,g1691,g1686,g1689,g1678]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1289,1545,0,1801]) (by decide +kernel) (push w168 (push w1438 (push w1446 (push w1018 (push w1691 (push w1686 (push w1689 (push w1678 emptyBook))))))))
def g1851 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,14,15]]
theorem w1851 : Wins g1851 := branching (S:=[g169,g1439,g1425,g419,g1680,g1672,g1675,g1678]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1289,1545,1801,0]) (by decide +kernel) (push w169 (push w1439 (push w1425 (push w419 (push w1680 (push w1672 (push w1675 (push w1678 emptyBook))))))))
def g1852 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[8,16],[13,14,15,16]]
theorem w1852 : Wins g1852 := branching (S:=[g403,g1262,g1441,g1766,g1807,g1821,g1831,g1841,g1848,g1849,g1850,g1851]) (c:=[8,0,264,520,0,0,771,0,1040,1283,1544,1800,0,2056,2312,2568,2824]) (by decide +kernel) (push w403 (push w1262 (push w1441 (push w1766 (push w1807 (push w1821 (push w1831 (push w1841 (push w1848 (push w1849 (push w1850 (push w1851 emptyBook))))))))))))
def g1853 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12]]
theorem w1853 : Wins g1853 := branching (S:=[g186,g1250,g1401,g1743,g1746,g1822,g1373,g1842,g1745]) (c:=[3,0,256,512,0,0,771,0,1027,1283,1536,1795,2051,0,0,0,0]) (by decide +kernel) (push w186 (push w1250 (push w1401 (push w1743 (push w1746 (push w1822 (push w1373 (push w1842 (push w1745 emptyBook)))))))))
def g1854 : Family := [[3,6,9],[0,2,6,10],[9,10,11,12],[14,15]]
theorem w1854 : Wins g1854 := branching (S:=[g173,g1488,g1145,g1658,g1672,g1755]) (c:=[6,0,6,6,0,0,265,0,0,518,774,1033,1033,0,1295,1294,0]) (by decide +kernel) (push w173 (push w1488 (push w1145 (push w1658 (push w1672 (push w1755 emptyBook))))))
def g1855 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[8,12,16],[14,15,16]]
theorem w1855 : Wins g1855 := branching (S:=[g223,g1265,g1443,g1768,g1808,g1823,g1832,g1843,g1848,g1853,g1854]) (c:=[3,0,256,520,0,0,771,0,1027,1283,1536,1795,2056,0,2320,2320,2568]) (by decide +kernel) (push w223 (push w1265 (push w1443 (push w1768 (push w1808 (push w1823 (push w1832 (push w1843 (push w1848 (push w1853 (push w1854 emptyBook)))))))))))
def g1856 : Family := [[0,2,6,10],[10,11,12],[8,12,16],[13,15,16]]
theorem w1856 : Wins g1856 := branching (S:=[g13,g1437,g1688,g1798,g1822,g1675]) (c:=[10,0,10,0,0,0,10,0,268,0,524,268,784,1040,0,1040,1292]) (by decide +kernel) (push w13 (push w1437 (push w1688 (push w1798 (push w1822 (push w1675 emptyBook))))))
def g1857 : Family := [[3,6,9],[0,2,6,10],[9,10,11,12],[13,15]]
theorem w1857 : Wins g1857 := branching (S:=[g1238,g1714,g1147,g1661,g1675,g1755]) (c:=[6,0,6,6,0,0,265,0,0,518,774,1033,1033,1295,0,1293,0]) (by decide +kernel) (push w1238 (push w1714 (push w1147 (push w1661 (push w1675 (push w1755 emptyBook))))))
def g1858 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[8,12,16],[13,15,16]]
theorem w1858 : Wins g1858 := branching (S:=[g225,g1268,g1445,g1770,g1809,g1856,g1834,g1844,g1849,g1853,g1857]) (c:=[3,0,256,520,0,0,771,0,1027,1283,1536,1795,2056,2320,0,2320,2568]) (by decide +kernel) (push w225 (push w1268 (push w1445 (push w1770 (push w1809 (push w1856 (push w1834 (push w1844 (push w1849 (push w1853 (push w1857 emptyBook)))))))))))
def g1859 : Family := [[0,2,6,10],[10,11,12],[8,12,16],[13,14,16]]
theorem w1859 : Wins g1859 := branching (S:=[g15,g1438,g1691,g1798,g1822,g1678]) (c:=[10,0,10,0,0,0,10,0,268,0,524,268,784,1040,1040,0,1292]) (by decide +kernel) (push w15 (push w1438 (push w1691 (push w1798 (push w1822 (push w1678 emptyBook))))))
def g1860 : Family := [[3,6,9],[0,2,6,10],[9,10,11,12],[13,14]]
theorem w1860 : Wins g1860 := branching (S:=[g180,g1491,g1019,g1663,g1678,g1755]) (c:=[6,0,6,6,0,0,265,0,0,518,774,1033,1033,1294,1293,0,0]) (by decide +kernel) (push w180 (push w1491 (push w1019 (push w1663 (push w1678 (push w1755 emptyBook))))))
def g1861 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[8,12,16],[13,14,16]]
theorem w1861 : Wins g1861 := branching (S:=[g227,g1271,g1447,g1772,g1810,g1859,g1836,g1845,g1850,g1853,g1860]) (c:=[3,0,256,520,0,0,771,0,1027,1283,1536,1795,2056,2320,2320,0,2568]) (by decide +kernel) (push w227 (push w1271 (push w1447 (push w1772 (push w1810 (push w1859 (push w1836 (push w1845 (push w1850 (push w1853 (push w1860 emptyBook)))))))))))
def g1862 : Family := [[3,6,9],[2,6,10],[9,10,11,12],[13,14,15]]
theorem w1862 : Wins g1862 := branching (S:=[g102,g341,g147,g156,g163,g169,g173,g1238,g180]) (c:=[0,0,6,6,0,0,265,0,0,518,774,1030,1286,1542,1798,2054,0]) (by decide +kernel) (push w102 (push w341 (push w147 (push w156 (push w163 (push w169 (push w173 (push w1238 (push w180 emptyBook)))))))))
def g1863 : Family := [[0,2,10],[10,11,12],[13,14,15]]
theorem w1863 : Wins g1863 := branching (S:=[g0,g1666,g10,g12,g14]) (c:=[10,0,10,0,0,0,0,0,0,0,256,10,10,522,778,1034,0]) (by decide +kernel) (push w0 (push w1666 (push w10 (push w12 (push w14 emptyBook)))))
def g1864 : Family := [[3,9],[0,2,10],[9,10,11,12],[13,14,15]]
theorem w1864 : Wins g1864 := branching (S:=[g341,g1272,g1425,g1863,g1487,g1488,g1714,g1491]) (c:=[9,0,265,521,0,0,0,0,0,771,1033,521,521,1289,1545,1801,0]) (by decide +kernel) (push w341 (push w1272 (push w1425 (push w1863 (push w1487 (push w1488 (push w1714 (push w1491 emptyBook))))))))
def g1865 : Family := [[3,6,9],[3,11,15],[13,14,15]]
theorem w1865 : Wins g1865 := branching (S:=[g127,g0,g1251,g14]) (c:=[0,0,0,15,0,0,259,0,0,259,0,259,0,527,527,771,0]) (by decide +kernel) (push w127 (push w0 (push w1251 (push w14 emptyBook))))
def g1866 : Family := [[3,9]]
theorem w1866 : Wins g1866 := branching (S:=[[]]) (c:=[0,0,0,9,0,0,0,0,0,3,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1867 : Family := [[3,6,9],[2,12]]
theorem w1867 : Wins g1867 := branching (S:=[g1251,g127,g1866,g1286]) (c:=[0,0,12,258,0,0,514,0,0,770,0,0,2,0,0,0,0]) (by decide +kernel) (push w1251 (push w127 (push w1866 (push w1286 emptyBook))))
def g1868 : Family := [[3,6,9],[2,12],[3,11,15],[13,14,15]]
theorem w1868 : Wins g1868 := branching (S:=[g1865,g1723,g290,g1867,g942]) (c:=[0,0,12,271,0,0,515,0,0,515,0,515,2,783,783,1027,0]) (by decide +kernel) (push w1865 (push w1723 (push w290 (push w1867 (push w942 emptyBook)))))
def g1869 : Family := [[3,6],[0,2,6,10],[10,11,12],[13,14,15]]
theorem w1869 : Wins g1869 := branching (S:=[g147,g1863,g1666,g999,g419,g1145,g1147,g1019]) (c:=[6,0,6,6,0,0,259,0,0,0,518,774,1030,1286,1542,1798,0]) (by decide +kernel) (push w147 (push w1863 (push w1666 (push w999 (push w419 (push w1145 (push w1147 (push w1019 emptyBook))))))))
def g1870 : Family := [[3,6,9],[9,10,11,12],[3,7,11,15]]
theorem w1870 : Wins g1870 := branching (S:=[g970,g89,g143,g1167,g159]) (c:=[0,0,0,9,0,0,259,259,0,515,777,1027,777,0,0,259,0]) (by decide +kernel) (push w970 (push w89 (push w143 (push w1167 (push w159 emptyBook)))))
def g1871 : Family := [[3,6,9],[0,6,10],[9,10,11,12]]
theorem w1871 : Wins g1871 := branching (S:=[g89,g1489,g143,g56,g159,g165]) (c:=[6,0,0,6,0,0,265,0,0,518,774,1030,1286,0,0,0,0]) (by decide +kernel) (push w89 (push w1489 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1872 : Family := [[2,7,12],[9,10,11,12],[7,11,15]]
theorem w1872 : Wins g1872 := branching (S:=[g89,g137,g143,g56,g159,g165]) (c:=[0,0,7,0,0,0,0,267,0,519,775,1031,1287,0,0,7,0]) (by decide +kernel) (push w89 (push w137 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1873 : Family := [[0,2,10],[2,7,12],[9,10,11,12]]
theorem w1873 : Wins g1873 := branching (S:=[g89,g1105,g143,g56,g159,g165]) (c:=[2,0,266,0,0,0,0,2,0,514,770,1026,1282,0,0,0,0]) (by decide +kernel) (push w89 (push w1105 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1874 : Family := [[3,6,9],[9,10,11,12],[3,11,15]]
theorem w1874 : Wins g1874 := branching (S:=[g91,g89,g143,g56,g159,g165]) (c:=[0,0,0,9,0,0,259,0,0,515,771,1027,1283,0,0,259,0]) (by decide +kernel) (push w91 (push w89 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g1875 : Family := [[0,2,6,10],[2,7,12],[10,11,12]]
theorem w1875 : Wins g1875 := branching (S:=[g143,g1256,g1434,g1671,g452]) (c:=[2,0,268,0,0,0,2,524,0,0,780,524,1026,0,0,0,0]) (by decide +kernel) (push w143 (push w1256 (push w1434 (push w1671 (push w452 emptyBook)))))
def g1876 : Family := [[3,6,9],[9,11,12],[3,7,11,15]]
theorem w1876 : Wins g1876 := branching (S:=[g970,g1167,g56,g128,g1169]) (c:=[0,0,0,9,0,0,265,515,0,771,0,1033,265,0,0,515,0]) (by decide +kernel) (push w970 (push w1167 (push w56 (push w128 (push w1169 emptyBook)))))
def g1877 : Family := [[0,2,6,10],[2,7,12],[9,10,12]]
theorem w1877 : Wins g1877 := branching (S:=[g159,g1256,g1434,g1671,g1225]) (c:=[2,0,268,0,0,0,2,524,0,524,780,0,1026,0,0,0,0]) (by decide +kernel) (push w159 (push w1256 (push w1434 (push w1671 (push w1225 emptyBook)))))
def g1878 : Family := [[3,6,9],[9,10,11],[3,7,11,15]]
theorem w1878 : Wins g1878 := branching (S:=[g970,g1167,g165,g452,g1169]) (c:=[0,0,0,9,0,0,265,515,0,771,265,1033,0,0,0,515,0]) (by decide +kernel) (push w970 (push w1167 (push w165 (push w452 (push w1169 emptyBook)))))
def g1879 : Family := [[0,2,6,10],[2,7,12],[9,10,11,12]]
theorem w1879 : Wins g1879 := branching (S:=[g89,g1256,g1434,g56,g165]) (c:=[2,0,268,0,0,0,2,2,0,524,770,524,1026,0,0,0,0]) (by decide +kernel) (push w89 (push w1256 (push w1434 (push w56 (push w165 emptyBook)))))
def g1880 : Family := [[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[3,7,11,15]]
theorem w1880 : Wins g1880 := branching (S:=[g1870,g1871,g1872,g1873,g1874,g1875,g1876,g1877,g1878,g1879]) (c:=[2,0,263,518,0,0,771,1026,0,1283,1538,1795,2050,0,0,2307,0]) (by decide +kernel) (push w1870 (push w1871 (push w1872 (push w1873 (push w1874 (push w1875 (push w1876 (push w1877 (push w1878 (push w1879 emptyBook))))))))))
def g1881 : Family := [[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[7,10,13],[3,7,11,15],[13,14,15]]
theorem w1881 : Wins g1881 := branching (S:=[g1862,g1273,g1448,g1864,g1868,g1869,g1837,g1846,g1851,g1854,g1880,g1860]) (c:=[7,0,263,519,0,0,775,1034,0,1287,1543,1799,2055,2311,2573,2823,0]) (by decide +kernel) (push w1862 (push w1273 (push w1448 (push w1864 (push w1868 (push w1869 (push w1837 (push w1846 (push w1851 (push w1854 (push w1880 (push w1860 emptyBook))))))))))))
def g1882 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[7,10,13],[3,7,11,15],[8,12,16],[13,14,15,16]]
theorem w1882 : Wins g1882 := branching (S:=[g231,g1274,g1449,g1757,g1774,g1796,g1812,g1827,g1838,g1847,g1852,g1855,g1858,g1861,g1881]) (c:=[3,0,263,519,0,775,1031,1292,1543,1795,2055,2311,2567,2823,3079,3335,3592]) (by decide +kernel) (push w231 (push w1274 (push w1449 (push w1757 (push w1774 (push w1796 (push w1812 (push w1827 (push w1838 (push w1847 (push w1852 (push w1855 (push w1858 (push w1861 (push w1881 emptyBook)))))))))))))))
def g1883 : Family := [[0,2,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1883 : Wins g1883 := branching (S:=[g19,g1423,g1741,g1742,g1743,g1425]) (c:=[10,0,10,0,268,0,0,0,0,10,524,10,784,1040,1040,1040,1292]) (by decide +kernel) (push w19 (push w1423 (push w1741 (push w1742 (push w1743 (push w1425 emptyBook))))))
def g1884 : Family := [[0,2,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1884 : Wins g1884 := branching (S:=[g18,g1,g19,g1741,g20,g23,g24,g25,g26]) (c:=[10,0,10,0,266,0,0,0,522,0,780,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1741 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1885 : Family := [[0,2,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1885 : Wins g1885 := branching (S:=[g18,g1,g19,g1741,g20,g23,g24,g25,g26]) (c:=[10,0,10,0,266,0,0,0,522,10,780,0,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1741 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1886 : Family := [[0,2,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1886 : Wins g1886 := branching (S:=[g20,g1742,g55,g62,g63,g64,g65]) (c:=[10,0,10,0,272,0,0,0,272,10,512,10,0,778,1034,1290,1546]) (by decide +kernel) (push w20 (push w1742 (push w55 (push w62 (push w63 (push w64 (push w65 emptyBook)))))))
def g1887 : Family := [[0,2,10],[9,10,11,12],[4,8,12]]
theorem w1887 : Wins g1887 := branching (S:=[g22,g1424,g1763,g240]) (c:=[10,0,10,0,268,0,0,0,268,10,524,10,778,0,0,0,0]) (by decide +kernel) (push w22 (push w1424 (push w1763 (push w240 emptyBook))))
def g1888 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1888 : Wins g1888 := branching (S:=[g23,g1743,g57,g62,g1887]) (c:=[10,0,10,0,272,0,0,0,272,10,512,10,778,0,272,272,1038]) (by decide +kernel) (push w23 (push w1743 (push w57 (push w62 (push w1887 emptyBook)))))
def g1889 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1889 : Wins g1889 := branching (S:=[g24,g1743,g71,g63,g1887]) (c:=[10,0,10,0,272,0,0,0,272,10,512,10,778,272,0,272,1037]) (by decide +kernel) (push w24 (push w1743 (push w71 (push w63 (push w1887 emptyBook)))))
def g1890 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1890 : Wins g1890 := branching (S:=[g25,g1743,g75,g64,g1887]) (c:=[10,0,10,0,272,0,0,0,272,10,512,10,778,272,272,0,1037]) (by decide +kernel) (push w25 (push w1743 (push w75 (push w64 (push w1887 emptyBook)))))
def g1891 : Family := [[0,2,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1891 : Wins g1891 := branching (S:=[g26,g1425,g1487,g65,g1887]) (c:=[10,0,10,0,268,0,0,0,268,10,524,10,778,1038,1037,1037,0]) (by decide +kernel) (push w26 (push w1425 (push w1487 (push w65 (push w1887 emptyBook)))))
def g1892 : Family := [[0,3,8],[3,9],[0,2,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1892 : Wins g1892 := branching (S:=[g232,g1278,g1451,g1744,g1883,g1884,g1369,g1885,g1886,g1888,g1889,g1890,g1891]) (c:=[3,0,256,521,771,0,0,0,1027,1283,1536,1795,2051,2307,2563,2819,3075]) (by decide +kernel) (push w232 (push w1278 (push w1451 (push w1744 (push w1883 (push w1884 (push w1369 (push w1885 (push w1886 (push w1888 (push w1889 (push w1890 (push w1891 emptyBook)))))))))))))
def g1893 : Family := [[3,8],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w1893 : Wins g1893 := branching (S:=[g94,g202,g31,g32,g138,g36,g38,g39]) (c:=[0,0,0,8,259,0,0,0,515,0,771,515,0,1027,1283,1539,1795]) (by decide +kernel) (push w94 (push w202 (push w31 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g1894 : Family := [[0,3],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w1894 : Wins g1894 := branching (S:=[g31,g94,g202,g32,g138,g36,g38,g39]) (c:=[3,0,0,256,515,0,0,0,0,0,771,3,0,1027,1283,1539,1795]) (by decide +kernel) (push w31 (push w94 (push w202 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g1895 : Family := [[0,3,8],[4,10,13],[3,15],[13,14,15,16]]
theorem w1895 : Wins g1895 := branching (S:=[g31,g1220,g202,g32,g138,g36,g38,g39]) (c:=[3,0,0,271,515,0,0,0,3,0,771,0,0,1027,1283,1539,1795]) (by decide +kernel) (push w31 (push w1220 (push w202 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g1896 : Family := [[9,10,11],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w1896 : Wins g1896 := branching (S:=[g9,g98,g20,g152,g166,g167,g168,g169]) (c:=[0,0,0,0,10,0,0,0,260,522,772,522,0,1028,1284,1540,1796]) (by decide +kernel) (push w9 (push w98 (push w20 (push w152 (push w166 (push w167 (push w168 (push w169 emptyBook))))))))
def g1897 : Family := [[9,10],[4,10,13]]
theorem w1897 : Wins g1897 := branching (S:=[[],g121]) (c:=[0,0,0,0,10,0,0,0,0,10,265,0,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1898 : Family := [[9,10,11],[4,10,13],[11,15],[13,14,15,16]]
theorem w1898 : Wins g1898 := branching (S:=[g106,g31,g32,g1897,g118,g36,g38,g39]) (c:=[0,0,0,0,10,0,0,0,0,267,523,783,0,1034,1291,1547,1803]) (by decide +kernel) (push w106 (push w31 (push w32 (push w1897 (push w118 (push w36 (push w38 (push w39 emptyBook))))))))
def g1899 : Family := [[9,11],[3,11,15]]
theorem w1899 : Wins g1899 := branching (S:=[[],g847]) (c:=[0,0,0,11,0,0,0,0,0,11,0,265,0,0,0,11,0]) (by decide +kernel) (push noGoals (push w847 emptyBook))
def g1900 : Family := [[9,10,11],[10,13],[3,11,15],[13,14,15,16]]
theorem w1900 : Wins g1900 := branching (S:=[g106,g745,g1899,g751,g746,g747,g748,g749]) (c:=[0,0,0,10,0,0,0,0,0,266,525,778,0,1034,1290,1546,1802]) (by decide +kernel) (push w106 (push w745 (push w1899 (push w751 (push w746 (push w747 (push w748 (push w749 emptyBook))))))))
def g1901 : Family := [[9,10,11],[4,10,13],[4,16],[13,14,15,16]]
theorem w1901 : Wins g1901 := branching (S:=[g654,g142,g152,g274,g166,g167,g168,g169]) (c:=[0,0,0,0,16,0,0,0,0,260,516,772,0,1028,1284,1540,1796]) (by decide +kernel) (push w654 (push w142 (push w152 (push w274 (push w166 (push w167 (push w168 (push w169 emptyBook))))))))
def g1902 : Family := [[0,3,8],[3,11,15],[4,8,16],[13,14,15,16]]
theorem w1902 : Wins g1902 := branching (S:=[g20,g106,g745,g42,g62,g63,g64,g749]) (c:=[3,0,0,264,520,0,0,0,771,0,0,3,0,1027,1283,1539,1800]) (by decide +kernel) (push w20 (push w106 (push w745 (push w42 (push w62 (push w63 (push w64 (push w749 emptyBook))))))))
def g1903 : Family := [[0,3,8],[3,15],[13,14,15,16]]
theorem w1903 : Wins g1903 := branching (S:=[g3,g1218,g5,g6,g7,g0]) (c:=[3,0,0,271,0,0,0,0,3,0,0,0,0,515,771,1027,1283]) (by decide +kernel) (push w3 (push w1218 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1904 : Family := [[0,3,8],[9,11],[3,11,15],[13,14,15,16]]
theorem w1904 : Wins g1904 := branching (S:=[g152,g1613,g1344,g1903,g1348,g1349,g1350,g1351]) (c:=[3,0,0,267,0,0,0,0,3,523,0,777,0,1035,1291,1547,1803]) (by decide +kernel) (push w152 (push w1613 (push w1344 (push w1903 (push w1348 (push w1349 (push w1350 (push w1351 emptyBook))))))))
def g1905 : Family := [[9,10],[13,14,15]]
theorem w1905 : Wins g1905 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,265,521,777,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1906 : Family := [[9,10],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w1906 : Wins g1906 := branching (S:=[g9,g274,g20,g1033,g62,g63,g64,g1905]) (c:=[0,0,0,0,10,0,0,0,260,522,777,0,0,1034,1290,1546,1796]) (by decide +kernel) (push w9 (push w274 (push w20 (push w1033 (push w62 (push w63 (push w64 (push w1905 emptyBook))))))))
def g1907 : Family := [[9,10],[14,15,16]]
theorem w1907 : Wins g1907 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,0,265,521,777]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1908 : Family := [[0,3,8],[9,10,11]]
theorem w1908 : Wins g1908 := branching (S:=[g165,g1320]) (c:=[3,0,0,0,0,0,0,0,0,266,265,265,0,0,0,0,0]) (by decide +kernel) (push w165 (push w1320 emptyBook))
def g1909 : Family := [[9,10,11],[14,16]]
theorem w1909 : Wins g1909 := branching (S:=[g37,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,0,272,0,270]) (by decide +kernel) (push w37 (push w165 emptyBook))
def g1910 : Family := [[0,3,8],[9,10,11],[3,11,15],[14,15,16]]
theorem w1910 : Wins g1910 := branching (S:=[g166,g1614,g1348,g1907,g1908,g1909]) (c:=[3,0,0,267,0,0,0,0,3,523,523,771,0,0,1039,1283,1039]) (by decide +kernel) (push w166 (push w1614 (push w1348 (push w1907 (push w1908 (push w1909 emptyBook))))))
def g1911 : Family := [[9,10,11],[15,16]]
theorem w1911 : Wins g1911 := branching (S:=[g35,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,0,0,272,271]) (by decide +kernel) (push w35 (push w165 emptyBook))
def g1912 : Family := [[9,10,11],[4,8,16]]
theorem w1912 : Wins g1912 := branching (S:=[g165,g752]) (c:=[0,0,0,0,8,0,0,0,4,266,265,265,0,0,0,0,4]) (by decide +kernel) (push w165 (push w752 emptyBook))
def g1913 : Family := [[9,10,11],[4,10,13],[4,8,16],[13,15,16]]
theorem w1913 : Wins g1913 := branching (S:=[g1833,g167,g63,g1653,g1911,g1912,g421]) (c:=[0,0,0,0,10,0,0,0,260,522,772,522,0,1028,0,1293,1540]) (by decide +kernel) (push w1833 (push w167 (push w63 (push w1653 (push w1911 (push w1912 (push w421 emptyBook)))))))
def g1914 : Family := [[9,10,11],[4,10,13],[4,8,16],[13,14,16]]
theorem w1914 : Wins g1914 := branching (S:=[g1835,g168,g64,g1654,g1909,g1912,g422]) (c:=[0,0,0,0,10,0,0,0,260,522,772,522,0,1028,1293,0,1540]) (by decide +kernel) (push w1835 (push w168 (push w64 (push w1654 (push w1909 (push w1912 (push w422 emptyBook)))))))
def g1915 : Family := [[0,3,8],[9,10,11],[3,11,15],[13,14,15]]
theorem w1915 : Wins g1915 := branching (S:=[g169,g1617,g1351,g1905,g1908,g422]) (c:=[3,0,0,267,0,0,0,0,3,523,523,771,0,1039,1039,1283,0]) (by decide +kernel) (push w169 (push w1617 (push w1351 (push w1905 (push w1908 (push w422 emptyBook))))))
def g1916 : Family := [[0,3,8],[9,10,11],[4,10,13],[3,11,15],[4,8,16],[13,14,15,16]]
theorem w1916 : Wins g1916 := branching (S:=[g1896,g1898,g1900,g1901,g1902,g1904,g1906,g1910,g1913,g1914,g1915]) (c:=[3,0,0,264,520,0,0,0,771,1034,1284,1539,0,1796,2051,2307,2564]) (by decide +kernel) (push w1896 (push w1898 (push w1900 (push w1901 (push w1902 (push w1904 (push w1906 (push w1910 (push w1913 (push w1914 (push w1915 emptyBook)))))))))))
def g1917 : Family := [[0,3,8],[4,10]]
theorem w1917 : Wins g1917 := branching (S:=[g93,g1320]) (c:=[3,0,0,0,266,0,0,0,0,0,260,0,0,0,0,0,0]) (by decide +kernel) (push w93 (push w1320 emptyBook))
def g1918 : Family := [[0,3,8],[4,10],[3,11,15],[14,15,16]]
theorem w1918 : Wins g1918 := branching (S:=[g138,g1221,g1321,g1917,g1222]) (c:=[3,0,0,271,522,0,0,0,3,0,516,3,0,0,783,1027,783]) (by decide +kernel) (push w138 (push w1221 (push w1321 (push w1917 (push w1222 emptyBook)))))
def g1919 : Family := [[0,3,8],[4,10,13],[3,11,15],[13,15,16]]
theorem w1919 : Wins g1919 := branching (S:=[g36,g1220,g1316,g1917,g1463]) (c:=[3,0,0,271,525,0,0,0,3,0,525,3,0,783,0,1027,525]) (by decide +kernel) (push w36 (push w1220 (push w1316 (push w1917 (push w1463 emptyBook)))))
def g1920 : Family := [[0,3,8],[4,10,13],[3,11],[13,14,16]]
theorem w1920 : Wins g1920 := branching (S:=[g38,g1223,g119,g124,g1222,g1463,g840]) (c:=[3,0,0,267,515,0,0,0,3,0,771,3,0,1027,1283,0,1539]) (by decide +kernel) (push w38 (push w1223 (push w119 (push w124 (push w1222 (push w1463 (push w840 emptyBook)))))))
def g1921 : Family := [[0,3,8],[4,10,13],[3,11,15],[13,14,15]]
theorem w1921 : Wins g1921 := branching (S:=[g39,g1220,g1316,g1917,g840]) (c:=[3,0,0,271,525,0,0,0,3,0,525,3,0,783,525,1027,0]) (by decide +kernel) (push w39 (push w1220 (push w1316 (push w1917 (push w840 emptyBook)))))
def g1922 : Family := [[0,3,8],[2,12],[9,10,11,12],[4,10,13],[3,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1922 : Wins g1922 := branching (S:=[g1893,g1317,g1224,g1780,g1894,g1322,g1895,g1916,g1918,g1919,g1920,g1921]) (c:=[12,0,268,524,780,0,0,0,1036,268,1292,1548,1794,2060,2316,2572,2828]) (by decide +kernel) (push w1893 (push w1317 (push w1224 (push w1780 (push w1894 (push w1322 (push w1895 (push w1916 (push w1918 (push w1919 (push w1920 (push w1921 emptyBook))))))))))))
def g1923 : Family := [[0,2,6,10],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w1923 : Wins g1923 := branching (S:=[g19,g1435,g1433,g42,g1436,g1437,g1438,g1439]) (c:=[10,0,10,0,268,0,10,0,0,0,524,268,778,1036,1292,1548,1804]) (by decide +kernel) (push w19 (push w1435 (push w1433 (push w42 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1924 : Family := [[0,2,6,10],[9,10,12],[4,12,16],[13,14,15,16]]
theorem w1924 : Wins g1924 := branching (S:=[g19,g1435,g1433,g42,g1436,g1437,g1438,g1439]) (c:=[10,0,10,0,268,0,10,0,0,268,524,0,778,1036,1292,1548,1804]) (by decide +kernel) (push w19 (push w1435 (push w1433 (push w42 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1925 : Family := [[0,6,10],[9,10,11]]
theorem w1925 : Wins g1925 := branching (S:=[[],g4]) (c:=[10,0,0,0,0,0,10,0,0,10,256,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g1926 : Family := [[0,2,6],[9,11]]
theorem w1926 : Wins g1926 := branching (S:=[g4,g1671]) (c:=[2,0,0,0,0,0,0,0,0,267,0,265,0,0,0,0,0]) (by decide +kernel) (push w4 (push w1671 emptyBook))
def g1927 : Family := [[0,2,6,10],[9,10,11],[13,14,15]]
theorem w1927 : Wins g1927 := branching (S:=[g0,g1680,g1745]) (c:=[10,0,10,0,0,0,10,0,0,10,265,10,0,526,525,525,0]) (by decide +kernel) (push w0 (push w1680 (push w1745 emptyBook)))
def g1928 : Family := [[0,2,6,10],[9,10,11],[4,16],[13,14,15,16]]
theorem w1928 : Wins g1928 := branching (S:=[g185,g1925,g1745,g1742,g42,g1926,g1927]) (c:=[16,0,272,0,528,0,784,0,0,1034,1296,1034,0,528,528,528,1540]) (by decide +kernel) (push w185 (push w1925 (push w1745 (push w1742 (push w42 (push w1926 (push w1927 emptyBook)))))))
def g1929 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w1929 : Wins g1929 := branching (S:=[g186,g1751,g1746,g1743,g1436,g1684,g1745,g1672]) (c:=[16,0,272,0,528,0,784,0,0,1036,1292,1036,1552,0,528,528,1804]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1436 (push w1684 (push w1745 (push w1672 emptyBook))))))))
def g1930 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w1930 : Wins g1930 := branching (S:=[g186,g1751,g1746,g1743,g1437,g1688,g1745,g1675]) (c:=[16,0,272,0,528,0,784,0,0,1036,1292,1036,1552,528,0,528,1804]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1437 (push w1688 (push w1745 (push w1675 emptyBook))))))))
def g1931 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w1931 : Wins g1931 := branching (S:=[g186,g1751,g1746,g1743,g1438,g1691,g1745,g1678]) (c:=[16,0,272,0,528,0,784,0,0,1036,1292,1036,1552,528,528,0,1804]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1438 (push w1691 (push w1745 (push w1678 emptyBook))))))))
def g1932 : Family := [[0,2,6,10],[9,10,11,12],[4,12],[13,14,15]]
theorem w1932 : Wins g1932 := branching (S:=[g188,g1257,g1439,g1425,g1680,g1927,g1672,g1675,g1678]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,524,1284,1548,1804,2060,0]) (by decide +kernel) (push w188 (push w1257 (push w1439 (push w1425 (push w1680 (push w1927 (push w1672 (push w1675 (push w1678 emptyBook)))))))))
def g1933 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1933 : Wins g1933 := branching (S:=[g235,g1279,g1330,g1747,g1883,g1923,g1333,g1924,g1928,g1929,g1930,g1931,g1932]) (c:=[3,0,256,512,771,0,1027,0,0,1283,1536,1795,2051,2307,2563,2819,3075]) (by decide +kernel) (push w235 (push w1279 (push w1330 (push w1747 (push w1883 (push w1923 (push w1333 (push w1924 (push w1928 (push w1929 (push w1930 (push w1931 (push w1932 emptyBook)))))))))))))
def g1934 : Family := [[0,2,10],[4,10,13],[13,14,15,16]]
theorem w1934 : Wins g1934 := branching (S:=[g3,g1763,g5,g6,g7,g0]) (c:=[10,0,10,0,10,0,0,0,0,0,269,0,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w1763 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1935 : Family := [[6,8],[0,2,6,10],[4,10,13],[13,14,15,16]]
theorem w1935 : Wins g1935 := branching (S:=[g31,g202,g1934,g32,g138,g36,g38,g39]) (c:=[6,0,6,0,262,0,520,0,6,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w31 (push w202 (push w1934 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g1936 : Family := [[6,7,8],[0,2,6],[4,7,13],[13,14,15,16]]
theorem w1936 : Wins g1936 := branching (S:=[g53,g1433,g1741,g32,g1684,g58,g59,g60]) (c:=[6,0,6,0,263,0,519,774,6,0,0,0,0,1031,1286,1542,1798]) (by decide +kernel) (push w53 (push w1433 (push w1741 (push w32 (push w1684 (push w58 (push w59 (push w60 emptyBook))))))))
def g1937 : Family := [[6,7,8],[0,2,6,10],[4,7,10,13],[13,14,15,16]]
theorem w1937 : Wins g1937 := branching (S:=[g331,g1435,g1423,g31,g53,g1436,g333,g334,g79]) (c:=[6,0,6,0,263,0,519,774,6,0,1030,0,0,1287,1542,1798,2054]) (by decide +kernel) (push w331 (push w1435 (push w1423 (push w31 (push w53 (push w1436 (push w333 (push w334 (push w79 emptyBook)))))))))
def g1938 : Family := [[0,2,6],[4,8,16],[13,14,15,16]]
theorem w1938 : Wins g1938 := branching (S:=[g20,g1671,g1680]) (c:=[2,0,0,0,272,0,0,0,272,0,0,0,0,272,272,272,516]) (by decide +kernel) (push w20 (push w1671 (push w1680 emptyBook)))
def g1939 : Family := [[0,2,6,10],[10,11],[4,8,16],[13,14,15,16]]
theorem w1939 : Wins g1939 := branching (S:=[g20,g9,g42,g1938,g62,g63,g64,g65]) (c:=[10,0,10,0,266,0,10,0,522,0,779,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w1938 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1940 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[14,15,16]]
theorem w1940 : Wins g1940 := branching (S:=[g23,g1436,g1684,g62,g1822,g1672]) (c:=[10,0,10,0,268,0,10,0,268,0,524,10,778,0,1040,1040,1292]) (by decide +kernel) (push w23 (push w1436 (push w1684 (push w62 (push w1822 (push w1672 emptyBook))))))
def g1941 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[13,15,16]]
theorem w1941 : Wins g1941 := branching (S:=[g24,g1437,g1688,g63,g1822,g1675]) (c:=[10,0,10,0,268,0,10,0,268,0,524,10,778,1040,0,1040,1292]) (by decide +kernel) (push w24 (push w1437 (push w1688 (push w63 (push w1822 (push w1675 emptyBook))))))
def g1942 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[13,14,16]]
theorem w1942 : Wins g1942 := branching (S:=[g25,g1438,g1691,g64,g1822,g1678]) (c:=[10,0,10,0,268,0,10,0,268,0,524,10,778,1040,1040,0,1292]) (by decide +kernel) (push w25 (push w1438 (push w1691 (push w64 (push w1822 (push w1678 emptyBook))))))
def g1943 : Family := [[6,7,8],[0,2,6,10]]
theorem w1943 : Wins g1943 := branching (S:=[[],g1424]) (c:=[6,0,6,0,0,0,263,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1424 emptyBook))
def g1944 : Family := [[6,7,8],[0,2,6,10],[4,7,10,13],[13,14,15]]
theorem w1944 : Wins g1944 := branching (S:=[g79,g1439,g1425,g39,g60,g1672,g1943]) (c:=[6,0,6,0,263,0,519,774,6,0,1030,0,0,1287,1549,1549,0]) (by decide +kernel) (push w79 (push w1439 (push w1425 (push w39 (push w60 (push w1672 (push w1943 emptyBook)))))))
def g1945 : Family := [[6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w1945 : Wins g1945 := branching (S:=[g236,g1280,g1748,g1884,g1935,g1923,g1936,g1937,g1939,g1940,g1941,g1942,g1944]) (c:=[7,0,263,0,519,0,775,1036,1287,0,1548,1804,2055,2311,2567,2823,3084]) (by decide +kernel) (push w236 (push w1280 (push w1748 (push w1884 (push w1935 (push w1923 (push w1936 (push w1937 (push w1939 (push w1940 (push w1941 (push w1942 (push w1944 emptyBook)))))))))))))
def g1946 : Family := [[0,2,6],[11,12],[4,8,12,16],[13,14,15,16]]
theorem w1946 : Wins g1946 := branching (S:=[g184,g1255,g1433,g1741,g1938,g1684,g1688,g1691,g1680]) (c:=[12,0,268,0,524,0,780,0,524,0,0,524,1035,1292,1548,1804,2060]) (by decide +kernel) (push w184 (push w1255 (push w1433 (push w1741 (push w1938 (push w1684 (push w1688 (push w1691 (push w1680 emptyBook)))))))))
def g1947 : Family := [[0,3,8],[0,2,6],[4,8,12,16],[13,14,15,16]]
theorem w1947 : Wins g1947 := branching (S:=[g184,g18,g1,g19,g20,g23,g24,g25,g26]) (c:=[8,0,256,256,512,0,256,0,768,0,0,0,1024,1280,1536,1792,2048]) (by decide +kernel) (push w184 (push w18 (push w1 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1948 : Family := [[0,3,8],[0,2,6],[4,8,16],[13,14,15,16]]
theorem w1948 : Wins g1948 := branching (S:=[g184,g20,g1433,g42,g62,g63,g64,g1680]) (c:=[8,0,256,256,520,0,256,0,768,0,0,0,0,1024,1280,1536,1800]) (by decide +kernel) (push w184 (push w20 (push w1433 (push w42 (push w62 (push w63 (push w64 (push w1680 emptyBook))))))))
def g1949 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1949 : Wins g1949 := branching (S:=[g237,g1281,g1368,g1259,g1369,g1333,g1946,g1947,g1948,g1374,g1375,g1376,g1377]) (c:=[3,0,256,512,768,0,1024,0,1280,1539,0,1801,2057,2304,2560,2816,3072]) (by decide +kernel) (push w237 (push w1281 (push w1368 (push w1259 (push w1369 (push w1333 (push w1946 (push w1947 (push w1948 (push w1374 (push w1375 (push w1376 (push w1377 emptyBook)))))))))))))
def g1950 : Family := [[0,2,6,10],[10,12],[4,8,12,16],[13,14,15,16]]
theorem w1950 : Wins g1950 := branching (S:=[g18,g1435,g1433,g20,g23,g24,g25,g1439]) (c:=[10,0,10,0,268,0,10,0,268,0,524,0,778,1034,1290,1546,1804]) (by decide +kernel) (push w18 (push w1435 (push w1433 (push w20 (push w23 (push w24 (push w25 (push w1439 emptyBook))))))))
def g1951 : Family := [[0,3,8],[0,2,6,10],[4,8,16],[13,14,15,16]]
theorem w1951 : Wins g1951 := branching (S:=[g158,g20,g1435,g42,g1436,g1437,g1438,g1439]) (c:=[8,0,256,520,520,0,256,0,768,0,256,0,0,1032,1288,1544,1800]) (by decide +kernel) (push w158 (push w20 (push w1435 (push w42 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook))))))))
def g1952 : Family := [[0,2,6,10],[9,10,12],[4,8,12,16],[14,15,16]]
theorem w1952 : Wins g1952 := branching (S:=[g23,g1436,g1684,g62,g1842,g1672]) (c:=[10,0,10,0,268,0,10,0,268,10,524,0,778,0,1040,1040,1292]) (by decide +kernel) (push w23 (push w1436 (push w1684 (push w62 (push w1842 (push w1672 emptyBook))))))
def g1953 : Family := [[0,2,6,10],[9,10,12],[4,8,12,16],[13,15,16]]
theorem w1953 : Wins g1953 := branching (S:=[g24,g1437,g1688,g63,g1842,g1675]) (c:=[10,0,10,0,268,0,10,0,268,10,524,0,778,1040,0,1040,1292]) (by decide +kernel) (push w24 (push w1437 (push w1688 (push w63 (push w1842 (push w1675 emptyBook))))))
def g1954 : Family := [[0,2,6,10],[9,10,12],[4,8,12,16],[13,14,16]]
theorem w1954 : Wins g1954 := branching (S:=[g25,g1438,g1691,g64,g1842,g1678]) (c:=[10,0,10,0,268,0,10,0,268,10,524,0,778,1040,1040,0,1292]) (by decide +kernel) (push w25 (push w1438 (push w1691 (push w64 (push w1842 (push w1678 emptyBook))))))
def g1955 : Family := [[0,2,6,10],[9,10,12],[4,8,12],[13,14,15]]
theorem w1955 : Wins g1955 := branching (S:=[g26,g1439,g1680,g65,g1672,g1675,g1678]) (c:=[10,0,10,0,268,0,10,0,268,268,524,0,778,1036,1292,1548,0]) (by decide +kernel) (push w26 (push w1439 (push w1680 (push w65 (push w1672 (push w1675 (push w1678 emptyBook)))))))
def g1956 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1956 : Wins g1956 := branching (S:=[g238,g1282,g1452,g1749,g1885,g1924,g1950,g1947,g1951,g1952,g1953,g1954,g1955]) (c:=[3,0,256,521,771,0,1027,0,1283,1539,1801,0,2057,2307,2563,2819,3075]) (by decide +kernel) (push w238 (push w1282 (push w1452 (push w1749 (push w1885 (push w1924 (push w1950 (push w1947 (push w1951 (push w1952 (push w1953 (push w1954 (push w1955 emptyBook)))))))))))))
def g1957 : Family := [[0,2,6],[14,15]]
theorem w1957 : Wins g1957 := branching (S:=[g10,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1671 emptyBook))
def g1958 : Family := [[0,2,6,10],[9,10,11],[14,15]]
theorem w1958 : Wins g1958 := branching (S:=[g10,g1957,g1745]) (c:=[10,0,10,0,0,0,10,0,0,10,265,10,0,0,527,526,0]) (by decide +kernel) (push w10 (push w1957 (push w1745 emptyBook)))
def g1959 : Family := [[0,2,6,10],[9,10,11],[4,8,16],[14,15,16]]
theorem w1959 : Wins g1959 := branching (S:=[g62,g1745,g1926,g1958]) (c:=[10,0,10,0,272,0,10,0,272,10,528,10,0,0,272,272,772]) (by decide +kernel) (push w62 (push w1745 (push w1926 (push w1958 emptyBook))))
def g1960 : Family := [[0,2,6],[13,15]]
theorem w1960 : Wins g1960 := branching (S:=[g12,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1671 emptyBook))
def g1961 : Family := [[0,2,6,10],[9,10,11],[13,15]]
theorem w1961 : Wins g1961 := branching (S:=[g12,g1960,g1745]) (c:=[10,0,10,0,0,0,10,0,0,10,265,10,0,527,0,525,0]) (by decide +kernel) (push w12 (push w1960 (push w1745 emptyBook)))
def g1962 : Family := [[0,2,6,10],[9,10,11],[4,8,16],[13,15,16]]
theorem w1962 : Wins g1962 := branching (S:=[g63,g1745,g1926,g1961]) (c:=[10,0,10,0,272,0,10,0,272,10,528,10,0,272,0,272,772]) (by decide +kernel) (push w63 (push w1745 (push w1926 (push w1961 emptyBook))))
def g1963 : Family := [[0,2,6],[13,14]]
theorem w1963 : Wins g1963 := branching (S:=[g14,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1671 emptyBook))
def g1964 : Family := [[0,2,6,10],[9,10,11],[13,14]]
theorem w1964 : Wins g1964 := branching (S:=[g14,g1963,g1745]) (c:=[10,0,10,0,0,0,10,0,0,10,265,10,0,526,525,0,0]) (by decide +kernel) (push w14 (push w1963 (push w1745 emptyBook)))
def g1965 : Family := [[0,2,6,10],[9,10,11],[4,8,16],[13,14,16]]
theorem w1965 : Wins g1965 := branching (S:=[g64,g1745,g1926,g1964]) (c:=[10,0,10,0,272,0,10,0,272,10,528,10,0,272,272,0,772]) (by decide +kernel) (push w64 (push w1745 (push w1926 (push w1964 emptyBook))))
def g1966 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1966 : Wins g1966 := branching (S:=[g239,g1284,g1441,g1750,g1886,g1928,g1939,g1948,g1951,g1959,g1962,g1965,g1851]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1801,2057,0,2307,2563,2819,3080]) (by decide +kernel) (push w239 (push w1284 (push w1441 (push w1750 (push w1886 (push w1928 (push w1939 (push w1948 (push w1951 (push w1959 (push w1962 (push w1965 (push w1851 emptyBook)))))))))))))
def g1967 : Family := [[0,6,10],[9,10,11,12],[4,8,12]]
theorem w1967 : Wins g1967 := branching (S:=[g22,g1256,g1354,g240]) (c:=[10,0,0,0,268,0,10,0,268,10,524,10,778,0,0,0,0]) (by decide +kernel) (push w22 (push w1256 (push w1354 (push w240 emptyBook))))
def g1968 : Family := [[0,2,6,10],[9,10,11,12],[4,8,12]]
theorem w1968 : Wins g1968 := branching (S:=[g22,g1434,g1671,g1745]) (c:=[10,0,10,0,268,0,10,0,268,268,524,268,772,0,0,0,0]) (by decide +kernel) (push w22 (push w1434 (push w1671 (push w1745 emptyBook))))
def g1969 : Family := [[0,2,6,10],[9,10,11,12],[4,8,12],[14,15]]
theorem w1969 : Wins g1969 := branching (S:=[g241,g1967,g1672,g1887,g1957,g1958,g1968]) (c:=[14,0,270,0,524,0,782,0,524,524,1036,524,1284,0,1551,1550,0]) (by decide +kernel) (push w241 (push w1967 (push w1672 (push w1887 (push w1957 (push w1958 (push w1968 emptyBook)))))))
def g1970 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1970 : Wins g1970 := branching (S:=[g242,g1288,g1398,g1752,g1888,g1929,g1940,g1374,g1952,g1959,g1853,g1969]) (c:=[3,0,256,512,771,0,1027,0,1283,1539,1792,2051,2307,0,2576,2576,2819]) (by decide +kernel) (push w242 (push w1288 (push w1398 (push w1752 (push w1888 (push w1929 (push w1940 (push w1374 (push w1952 (push w1959 (push w1853 (push w1969 emptyBook))))))))))))
def g1971 : Family := [[0,2,6,10],[9,10,11,12],[4,8,12],[13,15]]
theorem w1971 : Wins g1971 := branching (S:=[g241,g1967,g1675,g1887,g1960,g1961,g1968]) (c:=[13,0,269,0,524,0,781,0,524,524,1036,524,1284,1551,0,1549,0]) (by decide +kernel) (push w241 (push w1967 (push w1675 (push w1887 (push w1960 (push w1961 (push w1968 emptyBook)))))))
def g1972 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1972 : Wins g1972 := branching (S:=[g243,g1290,g1407,g1753,g1889,g1930,g1941,g1375,g1953,g1962,g1853,g1971]) (c:=[3,0,256,512,771,0,1027,0,1283,1539,1792,2051,2307,2576,0,2576,2819]) (by decide +kernel) (push w243 (push w1290 (push w1407 (push w1753 (push w1889 (push w1930 (push w1941 (push w1375 (push w1953 (push w1962 (push w1853 (push w1971 emptyBook))))))))))))
def g1973 : Family := [[0,2,6,10],[9,10,11,12],[4,8,12],[13,14]]
theorem w1973 : Wins g1973 := branching (S:=[g241,g1967,g1678,g1887,g1963,g1964,g1968]) (c:=[13,0,269,0,524,0,781,0,524,524,1036,524,1284,1550,1549,0,0]) (by decide +kernel) (push w241 (push w1967 (push w1678 (push w1887 (push w1963 (push w1964 (push w1968 emptyBook)))))))
def g1974 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1974 : Wins g1974 := branching (S:=[g244,g1292,g1412,g1754,g1890,g1931,g1942,g1376,g1954,g1965,g1853,g1973]) (c:=[3,0,256,512,771,0,1027,0,1283,1539,1792,2051,2307,2576,2576,0,2819]) (by decide +kernel) (push w244 (push w1292 (push w1412 (push w1754 (push w1890 (push w1931 (push w1942 (push w1376 (push w1954 (push w1965 (push w1853 (push w1973 emptyBook))))))))))))
def g1975 : Family := [[0,2,6,10],[10,11,12],[4,8,12],[13,14,15]]
theorem w1975 : Wins g1975 := branching (S:=[g26,g1439,g1680,g65,g1672,g1675,g1678]) (c:=[10,0,10,0,268,0,10,0,268,0,524,268,778,1036,1292,1548,0]) (by decide +kernel) (push w26 (push w1439 (push w1680 (push w65 (push w1672 (push w1675 (push w1678 emptyBook)))))))
def g1976 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1976 : Wins g1976 := branching (S:=[g245,g1294,g1448,g1756,g1891,g1932,g1975,g1377,g1955,g1851,g1969,g1971,g1973]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1792,2051,2312,2563,2819,3075,0]) (by decide +kernel) (push w245 (push w1294 (push w1448 (push w1756 (push w1891 (push w1932 (push w1975 (push w1377 (push w1955 (push w1851 (push w1969 (push w1971 (push w1973 emptyBook)))))))))))))
def g1977 : Family := [[0,3,8],[6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1977 : Wins g1977 := branching (S:=[g246,g1295,g1453,g1757,g1892,g1922,g1933,g1945,g1949,g1956,g1966,g1970,g1972,g1974,g1976]) (c:=[3,0,263,519,775,0,1031,1286,1543,1795,2055,2311,2567,2823,3079,3335,3591]) (by decide +kernel) (push w246 (push w1295 (push w1453 (push w1757 (push w1892 (push w1922 (push w1933 (push w1945 (push w1949 (push w1956 (push w1966 (push w1970 (push w1972 (push w1974 (push w1976 emptyBook)))))))))))))))
def g1978 : Family := [[9,11,12],[4,13],[13,14,15,16]]
theorem w1978 : Wins g1978 := branching (S:=[g56,g128,g252,g4,g153]) (c:=[0,0,0,0,13,0,0,0,0,269,0,525,781,1028,13,13,13]) (by decide +kernel) (push w56 (push w128 (push w252 (push w4 (push w153 emptyBook)))))
def g1979 : Family := [[0,2,10],[2,12],[9,10,11,12],[4,10,13],[13,14,15,16]]
theorem w1979 : Wins g1979 := branching (S:=[g248,g1298,g190,g1978,g254,g149,g256,g257,g258]) (c:=[2,0,268,0,522,0,0,0,0,522,770,522,1026,1290,1538,1794,2050]) (by decide +kernel) (push w248 (push w1298 (push w190 (push w1978 (push w254 (push w149 (push w256 (push w257 (push w258 emptyBook)))))))))
def g1980 : Family := [[0,2],[4,13],[13,14,15,16]]
theorem w1980 : Wins g1980 := branching (S:=[g32,g1763,g1767]) (c:=[2,0,0,0,269,0,0,0,0,0,0,0,0,516,269,269,269]) (by decide +kernel) (push w32 (push w1763 (push w1767 emptyBook)))
def g1981 : Family := [[2,12],[4,12,16],[14,15,16]]
theorem w1981 : Wins g1981 := branching (S:=[g5,g1598,g35,g37,g10]) (c:=[0,0,12,0,12,0,0,0,0,0,0,0,258,0,524,780,1036]) (by decide +kernel) (push w5 (push w1598 (push w35 (push w37 (push w10 emptyBook)))))
def g1982 : Family := [[0,2,10],[4,10,13],[13,15,16]]
theorem w1982 : Wins g1982 := branching (S:=[g6,g1763,g35,g1424]) (c:=[10,0,10,0,10,0,0,0,0,0,269,0,0,522,0,781,781]) (by decide +kernel) (push w6 (push w1763 (push w35 (push w1424 emptyBook))))
def g1983 : Family := [[0,2,10],[4,10,13],[13,14,16]]
theorem w1983 : Wins g1983 := branching (S:=[g7,g1763,g37,g1424]) (c:=[10,0,10,0,10,0,0,0,0,0,269,0,0,522,781,0,781]) (by decide +kernel) (push w7 (push w1763 (push w37 (push w1424 emptyBook))))
def g1984 : Family := [[0,2,10],[4,10,13],[13,14,15]]
theorem w1984 : Wins g1984 := branching (S:=[g0,g1763,g10,g1424]) (c:=[10,0,10,0,10,0,0,0,0,0,269,0,0,522,781,781,0]) (by decide +kernel) (push w0 (push w1763 (push w10 (push w1424 emptyBook))))
def g1985 : Family := [[0,2,10],[2,12],[9,10,11,12],[4,10,13],[4,12,16],[13,14,15,16]]
theorem w1985 : Wins g1985 := branching (S:=[g249,g1298,g1781,g1934,g1980,g1901,g1981,g1982,g1983,g1984]) (c:=[2,0,268,0,524,0,0,0,0,780,1036,780,1282,1546,1804,2060,2316]) (by decide +kernel) (push w249 (push w1298 (push w1781 (push w1934 (push w1980 (push w1901 (push w1981 (push w1982 (push w1983 (push w1984 emptyBook))))))))))
def g1986 : Family := [[5,8],[0,2,10],[4,10,13],[13,14,15,16]]
theorem w1986 : Wins g1986 := branching (S:=[g28,g1934,g1782,g596,g321,g325,g327]) (c:=[10,0,10,0,10,264,0,0,261,0,525,0,0,778,1034,1290,1546]) (by decide +kernel) (push w28 (push w1934 (push w1782 (push w596 (push w321 (push w325 (push w327 emptyBook)))))))
def g1987 : Family := [[9,11,12],[12,16]]
theorem w1987 : Wins g1987 := branching (S:=[[],g4]) (c:=[0,0,0,0,0,0,0,0,0,12,0,12,272,0,0,0,12]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g1988 : Family := [[5,8],[9,11,12],[8,12,16]]
theorem w1988 : Wins g1988 := branching (S:=[g56,g1987,g128,g252,g4]) (c:=[0,0,0,0,0,8,0,0,261,520,0,776,1032,0,0,0,8]) (by decide +kernel) (push w56 (push w1987 (push w128 (push w252 (push w4 emptyBook)))))
def g1989 : Family := [[9,11,12],[4,13],[4,12,16],[13,14,15,16]]
theorem w1989 : Wins g1989 := branching (S:=[g1987,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,0,0,13,0,0,0,0,260,0,516,772,1028,1284,1540,1796]) (by decide +kernel) (push w1987 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook))))))))
def g1990 : Family := [[5,8],[11,12],[13,14,15,16]]
theorem w1990 : Wins g1990 := branching (S:=[g140,g28,g1622,g1625,g1017,g1666]) (c:=[0,0,0,0,0,8,0,0,5,0,0,268,267,517,773,1029,1285]) (by decide +kernel) (push w140 (push w28 (push w1622 (push w1625 (push w1017 (push w1666 emptyBook))))))
def g1991 : Family := [[5,8],[9,12],[13,14,15,16]]
theorem w1991 : Wins g1991 := branching (S:=[g151,g28,g1647,g1648,g1649,g1650]) (c:=[0,0,0,0,0,8,0,0,5,268,0,0,265,517,773,1029,1285]) (by decide +kernel) (push w151 (push w28 (push w1647 (push w1648 (push w1649 (push w1650 emptyBook))))))
def g1992 : Family := [[5,8],[9,11],[13,14,15,16]]
theorem w1992 : Wins g1992 := branching (S:=[g152,g28,g1652,g1653,g1654,g54]) (c:=[0,0,0,0,0,8,0,0,5,267,0,265,0,517,773,1029,1285]) (by decide +kernel) (push w152 (push w28 (push w1652 (push w1653 (push w1654 (push w54 emptyBook))))))
def g1993 : Family := [[5,8],[9,11,12],[14,15,16]]
theorem w1993 : Wins g1993 := branching (S:=[g153,g1622,g1647,g1652,g1656,g1657,g1658]) (c:=[0,0,0,0,0,8,0,0,5,261,0,517,773,0,1029,1285,1541]) (by decide +kernel) (push w153 (push w1622 (push w1647 (push w1652 (push w1656 (push w1657 (push w1658 emptyBook)))))))
def g1994 : Family := [[9,11,12],[4,12,16]]
theorem w1994 : Wins g1994 := branching (S:=[[],g4]) (c:=[0,0,0,0,12,0,0,0,0,12,0,12,260,0,0,0,12]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g1995 : Family := [[5,8],[9,11,12],[4,8,12,16]]
theorem w1995 : Wins g1995 := branching (S:=[g56,g1994,g128,g252,g4]) (c:=[0,0,0,0,8,8,0,0,261,520,0,776,1032,0,0,0,8]) (by decide +kernel) (push w56 (push w1994 (push w128 (push w252 (push w4 emptyBook)))))
def g1996 : Family := [[5,8],[9,11,12],[13,14,15]]
theorem w1996 : Wins g1996 := branching (S:=[g156,g1666,g1650,g54,g1658,g1661,g1663]) (c:=[0,0,0,0,0,8,0,0,5,261,0,517,773,1029,1285,1541,0]) (by decide +kernel) (push w156 (push w1666 (push w1650 (push w54 (push w1658 (push w1661 (push w1663 emptyBook)))))))
def g1997 : Family := [[5,8],[9,11,12],[4,13],[4,8,12,16],[13,14,15,16]]
theorem w1997 : Wins g1997 := branching (S:=[g1988,g1978,g1989,g1990,g1991,g1992,g1993,g1995,g1996]) (c:=[0,0,0,0,13,264,0,0,517,772,0,1028,1284,1540,1805,1805,2052]) (by decide +kernel) (push w1988 (push w1978 (push w1989 (push w1990 (push w1991 (push w1992 (push w1993 (push w1995 (push w1996 emptyBook)))))))))
def g1998 : Family := [[10,11],[4,10,13],[13,14,15,16]]
theorem w1998 : Wins g1998 := branching (S:=[g3,g32,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,0,0,0,267,10,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w32 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1999 : Family := [[9,10],[4,10,13],[13,14,15,16]]
theorem w1999 : Wins g1999 := branching (S:=[g3,g32,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,0,0,10,265,0,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w32 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
end StripBook.Higher.Jagged.Sharp
