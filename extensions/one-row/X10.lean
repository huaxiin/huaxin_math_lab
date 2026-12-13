import X09
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g2000 : Family := [[5,8],[9,10,11],[14,15,16]]
theorem w2000 : Wins g2000 := branching (S:=[g166,g1010,g1652,g1907,g1911,g1909,g420]) (c:=[0,0,0,0,0,8,0,0,5,261,517,773,0,0,1029,1285,1541]) (by decide +kernel) (push w166 (push w1010 (push w1652 (push w1907 (push w1911 (push w1909 (push w420 emptyBook)))))))
def g2001 : Family := [[9,10,11],[4,10,13],[13,15,16]]
theorem w2001 : Wins g2001 := branching (S:=[g6,g4,g35,g165]) (c:=[0,0,0,0,10,0,0,0,0,10,269,10,0,522,0,781,781]) (by decide +kernel) (push w6 (push w4 (push w35 (push w165 emptyBook))))
def g2002 : Family := [[9,10,11],[4,10,13],[13,14,16]]
theorem w2002 : Wins g2002 := branching (S:=[g7,g4,g37,g165]) (c:=[0,0,0,0,10,0,0,0,0,10,269,10,0,522,781,0,781]) (by decide +kernel) (push w7 (push w4 (push w37 (push w165 emptyBook))))
def g2003 : Family := [[9,10,11],[4,10,13],[13,14,15]]
theorem w2003 : Wins g2003 := branching (S:=[g0,g4,g10,g165]) (c:=[0,0,0,0,10,0,0,0,0,10,269,10,0,522,781,781,0]) (by decide +kernel) (push w0 (push w4 (push w10 (push w165 emptyBook))))
def g2004 : Family := [[5,8],[9,10,11],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w2004 : Wins g2004 := branching (S:=[g306,g254,g1901,g1998,g1992,g1999,g2000,g2001,g2002,g2003]) (c:=[0,0,0,0,8,264,0,0,517,776,1028,1288,0,1540,1800,2056,2312]) (by decide +kernel) (push w306 (push w254 (push w1901 (push w1998 (push w1992 (push w1999 (push w2000 (push w2001 (push w2002 (push w2003 emptyBook))))))))))
def g2005 : Family := [[5,8],[4,8,16],[14,15,16]]
theorem w2005 : Wins g2005 := branching (S:=[g5,g1598,g35,g37,g10]) (c:=[0,0,0,0,8,8,0,0,261,0,0,0,0,0,520,776,1032]) (by decide +kernel) (push w5 (push w1598 (push w35 (push w37 (push w10 emptyBook)))))
def g2006 : Family := [[2,12],[15,16]]
theorem w2006 : Wins g2006 := branching (S:=[g35,g137]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,0,0,272,271]) (by decide +kernel) (push w35 (push w137 emptyBook))
def g2007 : Family := [[2,12],[14,15]]
theorem w2007 : Wins g2007 := branching (S:=[g10,g137]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,0,271,270,0]) (by decide +kernel) (push w10 (push w137 emptyBook))
def g2008 : Family := [[5,8],[2,12],[4,8,12,16],[14,15,16]]
theorem w2008 : Wins g2008 := branching (S:=[g596,g149,g1981,g2005,g2006,g916,g2007]) (c:=[0,0,12,0,264,264,0,0,517,0,0,0,770,0,1032,1288,1544]) (by decide +kernel) (push w596 (push w149 (push w1981 (push w2005 (push w2006 (push w916 (push w2007 emptyBook)))))))
def g2009 : Family := [[5,8],[0,2,10]]
theorem w2009 : Wins g2009 := branching (S:=[g262,g1424]) (c:=[2,0,0,0,0,264,0,0,261,0,0,0,0,0,0,0,0]) (by decide +kernel) (push w262 (push w1424 emptyBook))
def g2010 : Family := [[5,8],[0,2,10],[4,10,13],[13,15,16]]
theorem w2010 : Wins g2010 := branching (S:=[g321,g1982,g1782,g913,g2009]) (c:=[10,0,10,0,10,264,0,0,261,0,525,0,0,778,0,1037,1037]) (by decide +kernel) (push w321 (push w1982 (push w1782 (push w913 (push w2009 emptyBook)))))
def g2011 : Family := [[5,8],[0,2,10],[4,10,13],[13,14,16]]
theorem w2011 : Wins g2011 := branching (S:=[g325,g1983,g1782,g914,g2009]) (c:=[10,0,10,0,10,264,0,0,261,0,525,0,0,778,1037,0,1037]) (by decide +kernel) (push w325 (push w1983 (push w1782 (push w914 (push w2009 emptyBook)))))
def g2012 : Family := [[5,8],[0,2,10],[4,10,13],[13,14,15]]
theorem w2012 : Wins g2012 := branching (S:=[g327,g1984,g1782,g815,g2009]) (c:=[10,0,10,0,10,264,0,0,261,0,525,0,0,778,1037,1037,0]) (by decide +kernel) (push w327 (push w1984 (push w1782 (push w815 (push w2009 emptyBook)))))
def g2013 : Family := [[5,8],[0,2,10],[2,12],[9,10,11,12],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2013 : Wins g2013 := branching (S:=[g259,g1300,g1783,g1979,g1985,g1986,g1997,g2004,g2008,g2010,g2011,g2012]) (c:=[2,0,268,0,524,776,0,0,1029,1292,1538,1292,1794,2058,2316,2572,2828]) (by decide +kernel) (push w259 (push w1300 (push w1783 (push w1979 (push w1985 (push w1986 (push w1997 (push w2004 (push w2008 (push w2010 (push w2011 (push w2012 emptyBook))))))))))))
def g2014 : Family := [[0,2,10],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w2014 : Wins g2014 := branching (S:=[g19,g1423,g1741,g42,g43,g44,g45,g1425]) (c:=[10,0,10,0,268,0,0,0,0,0,524,10,778,1034,1290,1546,1804]) (by decide +kernel) (push w19 (push w1423 (push w1741 (push w42 (push w43 (push w44 (push w45 (push w1425 emptyBook))))))))
def g2015 : Family := [[0,2],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w2015 : Wins g2015 := branching (S:=[g41,g1741,g1764,g1767,g1769,g1771,g1487]) (c:=[2,0,0,0,268,0,0,0,0,268,0,268,528,780,1036,1292,1548]) (by decide +kernel) (push w41 (push w1741 (push w1764 (push w1767 (push w1769 (push w1771 (push w1487 emptyBook)))))))
def g2016 : Family := [[0,2,10],[9,10,12],[4,12,16],[13,14,15,16]]
theorem w2016 : Wins g2016 := branching (S:=[g19,g1423,g1741,g42,g43,g44,g45,g1425]) (c:=[10,0,10,0,268,0,0,0,0,10,524,0,778,1034,1290,1546,1804]) (by decide +kernel) (push w19 (push w1423 (push w1741 (push w42 (push w43 (push w44 (push w45 (push w1425 emptyBook))))))))
def g2017 : Family := [[0,2,10],[9,10,11],[4,16],[13,14,15,16]]
theorem w2017 : Wins g2017 := branching (S:=[g42,g1742,g1764,g1765]) (c:=[10,0,10,0,272,0,0,0,0,10,528,10,0,272,272,272,772]) (by decide +kernel) (push w42 (push w1742 (push w1764 (push w1765 emptyBook))))
def g2018 : Family := [[0,2,10],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w2018 : Wins g2018 := branching (S:=[g43,g1743,g1767,g1742,g1488]) (c:=[10,0,10,0,272,0,0,0,0,10,524,10,784,0,272,272,1036]) (by decide +kernel) (push w43 (push w1743 (push w1767 (push w1742 (push w1488 emptyBook)))))
def g2019 : Family := [[0,2,10],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w2019 : Wins g2019 := branching (S:=[g44,g1743,g1769,g1742,g1714]) (c:=[10,0,10,0,272,0,0,0,0,10,524,10,784,272,0,272,1036]) (by decide +kernel) (push w44 (push w1743 (push w1769 (push w1742 (push w1714 emptyBook)))))
def g2020 : Family := [[0,2,10],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w2020 : Wins g2020 := branching (S:=[g45,g1743,g1771,g1742,g1491]) (c:=[10,0,10,0,272,0,0,0,0,10,524,10,784,272,272,0,1036]) (by decide +kernel) (push w45 (push w1743 (push w1771 (push w1742 (push w1491 emptyBook)))))
def g2021 : Family := [[0,2,10],[9,10,11,12],[4,12],[13,14,15]]
theorem w2021 : Wins g2021 := branching (S:=[g46,g1425,g1487,g1765,g1488,g1714,g1491]) (c:=[10,0,10,0,268,0,0,0,0,268,524,268,772,1036,1292,1548,0]) (by decide +kernel) (push w46 (push w1425 (push w1487 (push w1765 (push w1488 (push w1714 (push w1491 emptyBook)))))))
def g2022 : Family := [[5,7],[0,2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,12,16],[13,14,15,16]]
theorem w2022 : Wins g2022 := branching (S:=[g260,g1301,g1759,g1883,g1985,g2014,g2015,g2016,g2017,g2018,g2019,g2020,g2021]) (c:=[7,0,263,0,519,775,0,1029,0,1287,1543,1799,2055,2311,2567,2823,3079]) (by decide +kernel) (push w260 (push w1301 (push w1759 (push w1883 (push w1985 (push w2014 (push w2015 (push w2016 (push w2017 (push w2018 (push w2019 (push w2020 (push w2021 emptyBook)))))))))))))
def g2023 : Family := [[5,7,8],[0,2],[4,7,13],[13,14,15,16]]
theorem w2023 : Wins g2023 := branching (S:=[g263,g1741,g1782,g1767,g1769,g1771,g1487]) (c:=[2,0,0,0,263,263,0,525,263,0,0,0,0,775,1031,1287,1543]) (by decide +kernel) (push w263 (push w1741 (push w1782 (push w1767 (push w1769 (push w1771 (push w1487 emptyBook)))))))
def g2024 : Family := [[0,2],[4,8,16],[13,14,15,16]]
theorem w2024 : Wins g2024 := branching (S:=[g20,g1763,g65]) (c:=[2,0,0,0,272,0,0,0,272,0,0,0,0,272,272,272,512]) (by decide +kernel) (push w20 (push w1763 (push w65 emptyBook)))
def g2025 : Family := [[0,2,10],[10,11],[4,8,16],[13,14,15,16]]
theorem w2025 : Wins g2025 := branching (S:=[g20,g9,g42,g2024,g62,g63,g64,g65]) (c:=[10,0,10,0,266,0,0,0,522,0,779,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w2024 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g2026 : Family := [[0,2,10],[10,11,12]]
theorem w2026 : Wins g2026 := branching (S:=[[],g128]) (c:=[10,0,10,0,0,0,0,0,0,0,256,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g2027 : Family := [[0,2,10],[10,11,12],[4,8,12,16],[14,15,16]]
theorem w2027 : Wins g2027 := branching (S:=[g23,g11,g43,g1767,g62,g2026,g69]) (c:=[10,0,10,0,266,0,0,0,522,0,780,10,1034,0,1296,1296,1546]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1767 (push w62 (push w2026 (push w69 emptyBook)))))))
def g2028 : Family := [[0,2,10],[10,11,12],[4,8,12,16],[13,15,16]]
theorem w2028 : Wins g2028 := branching (S:=[g24,g13,g44,g1769,g63,g2026,g73]) (c:=[10,0,10,0,266,0,0,0,522,0,780,10,1034,1296,0,1296,1546]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1769 (push w63 (push w2026 (push w73 emptyBook)))))))
def g2029 : Family := [[0,2,10],[10,11,12],[4,8,12,16],[13,14,16]]
theorem w2029 : Wins g2029 := branching (S:=[g25,g15,g45,g1771,g64,g2026,g76]) (c:=[10,0,10,0,266,0,0,0,522,0,780,10,1034,1296,1296,0,1546]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1771 (push w64 (push w2026 (push w76 emptyBook)))))))
def g2030 : Family := [[5,7,8],[0,2,10]]
theorem w2030 : Wins g2030 := branching (S:=[g80,g1424]) (c:=[2,0,0,0,0,263,0,261,261,0,0,0,0,0,0,0,0]) (by decide +kernel) (push w80 (push w1424 emptyBook))
def g2031 : Family := [[5,7,8],[0,2,10],[4,7,10,13],[13,14,15]]
theorem w2031 : Wins g2031 := branching (S:=[g81,g1425,g327,g1487,g1488,g2030]) (c:=[10,0,10,0,263,263,0,522,263,0,775,0,0,1031,1293,1293,0]) (by decide +kernel) (push w81 (push w1425 (push w327 (push w1487 (push w1488 (push w2030 emptyBook))))))
def g2032 : Family := [[5,7,8],[0,2,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2032 : Wins g2032 := branching (S:=[g261,g1303,g1760,g1884,g1986,g2014,g2023,g2025,g2027,g2028,g2029,g2031]) (c:=[10,0,263,0,519,775,0,1036,1287,0,1548,10,1799,2055,2311,2567,2828]) (by decide +kernel) (push w261 (push w1303 (push w1760 (push w1884 (push w1986 (push w2014 (push w2023 (push w2025 (push w2027 (push w2028 (push w2029 (push w2031 emptyBook))))))))))))
def g2033 : Family := [[0,2],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w2033 : Wins g2033 := branching (S:=[g8,g1741,g1764,g1767,g1769,g1771,g1487]) (c:=[2,0,0,0,0,0,0,0,268,268,0,268,528,780,1036,1292,1548]) (by decide +kernel) (push w8 (push w1741 (push w1764 (push w1767 (push w1769 (push w1771 (push w1487 emptyBook)))))))
def g2034 : Family := [[0,2],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w2034 : Wins g2034 := branching (S:=[g21,g1741,g55,g57,g71,g75,g1487]) (c:=[2,0,0,0,268,0,0,0,268,268,0,268,512,768,1024,1280,1548]) (by decide +kernel) (push w21 (push w1741 (push w55 (push w57 (push w71 (push w75 (push w1487 emptyBook)))))))
def g2035 : Family := [[0,2],[9,11],[4,8,16],[13,14,15,16]]
theorem w2035 : Wins g2035 := branching (S:=[g55,g1764,g2024,g410]) (c:=[2,0,0,0,272,0,0,0,272,523,0,521,0,272,272,272,768]) (by decide +kernel) (push w55 (push w1764 (push w2024 (push w410 emptyBook))))
def g2036 : Family := [[0,2],[9,11,12]]
theorem w2036 : Wins g2036 := branching (S:=[g56,g128,g252,g4]) (c:=[2,0,0,0,0,0,0,0,0,256,0,512,768,0,0,0,0]) (by decide +kernel) (push w56 (push w128 (push w252 (push w4 emptyBook))))
def g2037 : Family := [[0,2],[14,15]]
theorem w2037 : Wins g2037 := branching (S:=[g10,g1763]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1763 emptyBook))
def g2038 : Family := [[0,2],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w2038 : Wins g2038 := branching (S:=[g57,g1767,g1764,g2036,g2037]) (c:=[2,0,0,0,268,0,0,0,268,268,0,268,528,0,784,784,1036]) (by decide +kernel) (push w57 (push w1767 (push w1764 (push w2036 (push w2037 emptyBook)))))
def g2039 : Family := [[0,2],[13,15]]
theorem w2039 : Wins g2039 := branching (S:=[g12,g1763]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1763 emptyBook))
def g2040 : Family := [[0,2],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w2040 : Wins g2040 := branching (S:=[g71,g1769,g1764,g2036,g2039]) (c:=[2,0,0,0,268,0,0,0,268,268,0,268,528,784,0,784,1036]) (by decide +kernel) (push w71 (push w1769 (push w1764 (push w2036 (push w2039 emptyBook)))))
def g2041 : Family := [[0,2],[13,14]]
theorem w2041 : Wins g2041 := branching (S:=[g14,g1763]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1763 emptyBook))
def g2042 : Family := [[0,2],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w2042 : Wins g2042 := branching (S:=[g75,g1771,g1764,g2036,g2041]) (c:=[2,0,0,0,268,0,0,0,268,268,0,268,528,784,784,0,1036]) (by decide +kernel) (push w75 (push w1771 (push w1764 (push w2036 (push w2041 emptyBook)))))
def g2043 : Family := [[0,2],[9,11,12],[4,8,12],[13,14,15]]
theorem w2043 : Wins g2043 := branching (S:=[g1304,g1487,g410,g2037,g2039,g2041]) (c:=[2,0,0,0,268,0,0,0,268,268,0,268,512,780,1036,1292,0]) (by decide +kernel) (push w1304 (push w1487 (push w410 (push w2037 (push w2039 (push w2041 emptyBook))))))
def g2044 : Family := [[5,7,8],[0,2],[2,7,12],[9,11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w2044 : Wins g2044 := branching (S:=[g271,g1305,g2033,g2034,g1997,g2015,g2023,g2035,g2038,g2040,g2042,g2043]) (c:=[2,0,256,0,519,775,0,1026,1287,1548,0,1548,1799,2055,2311,2567,2823]) (by decide +kernel) (push w271 (push w1305 (push w2033 (push w2034 (push w1997 (push w2015 (push w2023 (push w2035 (push w2038 (push w2040 (push w2042 (push w2043 emptyBook))))))))))))
def g2045 : Family := [[0,2,10],[9,10],[4,8,16],[13,14,15,16]]
theorem w2045 : Wins g2045 := branching (S:=[g20,g9,g42,g2024,g62,g63,g64,g65]) (c:=[10,0,10,0,266,0,0,0,522,10,777,0,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w2024 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g2046 : Family := [[0,2,10],[9,10,12]]
theorem w2046 : Wins g2046 := branching (S:=[[],g252]) (c:=[10,0,10,0,0,0,0,0,0,10,256,0,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w252 emptyBook))
def g2047 : Family := [[0,2,10],[9,10,12],[4,8,12,16],[14,15,16]]
theorem w2047 : Wins g2047 := branching (S:=[g23,g11,g43,g1767,g62,g2046,g69]) (c:=[10,0,10,0,266,0,0,0,522,10,780,0,1034,0,1296,1296,1546]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1767 (push w62 (push w2046 (push w69 emptyBook)))))))
def g2048 : Family := [[0,2,10],[9,10,12],[4,8,12,16],[13,15,16]]
theorem w2048 : Wins g2048 := branching (S:=[g24,g13,g44,g1769,g63,g2046,g73]) (c:=[10,0,10,0,266,0,0,0,522,10,780,0,1034,1296,0,1296,1546]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1769 (push w63 (push w2046 (push w73 emptyBook)))))))
def g2049 : Family := [[0,2,10],[9,10,12],[4,8,12,16],[13,14,16]]
theorem w2049 : Wins g2049 := branching (S:=[g25,g15,g45,g1771,g64,g2046,g76]) (c:=[10,0,10,0,266,0,0,0,522,10,780,0,1034,1296,1296,0,1546]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1771 (push w64 (push w2046 (push w76 emptyBook)))))))
def g2050 : Family := [[5,7,8],[0,2,10],[2,7,12],[9,10,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2050 : Wins g2050 := branching (S:=[g261,g1307,g1762,g1885,g1986,g2016,g2023,g2045,g2047,g2048,g2049,g2031]) (c:=[10,0,263,0,519,775,0,1036,1287,10,1548,0,1799,2055,2311,2567,2828]) (by decide +kernel) (push w261 (push w1307 (push w1762 (push w1885 (push w1986 (push w2016 (push w2023 (push w2045 (push w2047 (push w2048 (push w2049 (push w2031 emptyBook))))))))))))
def g2051 : Family := [[3,8],[4,8,16],[13,14,15,16]]
theorem w2051 : Wins g2051 := branching (S:=[g3,g42,g5,g6,g7,g0]) (c:=[0,0,0,8,8,0,0,0,259,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w42 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2052 : Family := [[0,3,8],[0,2],[4,8,16],[13,14,15,16]]
theorem w2052 : Wins g2052 := branching (S:=[g2051,g20,g9,g42,g62,g63,g64,g65]) (c:=[2,0,256,256,512,0,0,0,768,0,0,0,0,1024,1280,1536,1792]) (by decide +kernel) (push w2051 (push w20 (push w9 (push w42 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g2053 : Family := [[0,3,8],[0,2,10],[4,8,16],[13,14,15,16]]
theorem w2053 : Wins g2053 := branching (S:=[g104,g20,g1423,g42,g62,g63,g64,g1425]) (c:=[8,0,256,256,520,0,0,0,768,0,256,0,0,1024,1280,1536,1800]) (by decide +kernel) (push w104 (push w20 (push w1423 (push w42 (push w62 (push w63 (push w64 (push w1425 emptyBook))))))))
def g2054 : Family := [[0,2,10],[9,10,11],[4,8,16],[14,15,16]]
theorem w2054 : Wins g2054 := branching (S:=[g62,g1742,g1764,g413]) (c:=[10,0,10,0,272,0,0,0,272,10,528,10,0,0,272,272,778]) (by decide +kernel) (push w62 (push w1742 (push w1764 (push w413 emptyBook))))
def g2055 : Family := [[0,2,10],[9,10,11],[4,8,16],[13,15,16]]
theorem w2055 : Wins g2055 := branching (S:=[g63,g1742,g1764,g415]) (c:=[10,0,10,0,272,0,0,0,272,10,528,10,0,272,0,272,778]) (by decide +kernel) (push w63 (push w1742 (push w1764 (push w415 emptyBook))))
def g2056 : Family := [[0,2,10],[9,10,11],[4,8,16],[13,14,16]]
theorem w2056 : Wins g2056 := branching (S:=[g64,g1742,g1764,g417]) (c:=[10,0,10,0,272,0,0,0,272,10,528,10,0,272,272,0,778]) (by decide +kernel) (push w64 (push w1742 (push w1764 (push w417 emptyBook))))
def g2057 : Family := [[0,2,10],[9,10,11],[4,8],[13,14,15]]
theorem w2057 : Wins g2057 := branching (S:=[g65,g1765,g410,g413,g415,g417]) (c:=[10,0,10,0,264,0,0,0,260,10,512,10,0,778,1034,1290,0]) (by decide +kernel) (push w65 (push w1765 (push w410 (push w413 (push w415 (push w417 emptyBook))))))
def g2058 : Family := [[0,3,8],[3,9],[0,2,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w2058 : Wins g2058 := branching (S:=[g404,g1392,g1482,g1766,g2017,g2025,g2052,g2053,g2054,g2055,g2056,g2057]) (c:=[3,0,256,521,771,0,0,0,1027,1283,1545,1801,0,2051,2307,2563,2819]) (by decide +kernel) (push w404 (push w1392 (push w1482 (push w1766 (push w2017 (push w2025 (push w2052 (push w2053 (push w2054 (push w2055 (push w2056 (push w2057 emptyBook))))))))))))
def g2059 : Family := [[2,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w2059 : Wins g2059 := branching (S:=[g23,g11,g43,g57,g62,g67,g68,g69]) (c:=[0,0,10,0,266,0,0,0,522,10,770,10,1034,0,1290,1546,1802]) (by decide +kernel) (push w23 (push w11 (push w43 (push w57 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g2060 : Family := [[3,9],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w2060 : Wins g2060 := branching (S:=[g23,g11,g43,g1695,g62,g67,g68,g69]) (c:=[0,0,0,9,265,0,0,0,521,771,0,9,1033,0,1289,1545,1801]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1695 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g2061 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[15,16]]
theorem w2061 : Wins g2061 := branching (S:=[g67,g1743,g2026,g2036,g2046,g1742,g1887]) (c:=[10,0,10,0,272,0,0,0,272,528,784,1040,1296,0,0,272,1551]) (by decide +kernel) (push w67 (push w1743 (push w2026 (push w2036 (push w2046 (push w1742 (push w1887 emptyBook)))))))
def g2062 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[14,16]]
theorem w2062 : Wins g2062 := branching (S:=[g68,g1743,g2026,g2036,g2046,g1742,g1887]) (c:=[10,0,10,0,272,0,0,0,272,528,784,1040,1296,0,272,0,1550]) (by decide +kernel) (push w68 (push w1743 (push w2026 (push w2036 (push w2046 (push w1742 (push w1887 emptyBook)))))))
def g2063 : Family := [[0,2,10],[9,10,11,12],[4,8,12],[14,15]]
theorem w2063 : Wins g2063 := branching (S:=[g69,g1488,g2037,g413,g1887]) (c:=[10,0,10,0,268,0,0,0,268,10,524,10,778,0,1039,1038,0]) (by decide +kernel) (push w69 (push w1488 (push w2037 (push w413 (push w1887 emptyBook)))))
def g2064 : Family := [[0,3,8],[3,9],[0,2,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w2064 : Wins g2064 := branching (S:=[g2059,g1399,g1483,g1768,g2018,g2027,g2060,g2047,g2054,g2061,g2062,g2063]) (c:=[3,0,256,521,771,0,0,0,1027,1283,1536,1795,2051,0,2307,2563,2819]) (by decide +kernel) (push w2059 (push w1399 (push w1483 (push w1768 (push w2018 (push w2027 (push w2060 (push w2047 (push w2054 (push w2061 (push w2062 (push w2063 emptyBook))))))))))))
def g2065 : Family := [[0,2,10],[9,10,11,12],[4,8,12,16],[13,16]]
theorem w2065 : Wins g2065 := branching (S:=[g72,g1743,g2026,g2036,g2046,g1742,g1887]) (c:=[10,0,10,0,272,0,0,0,272,528,784,1040,1296,272,0,0,1549]) (by decide +kernel) (push w72 (push w1743 (push w2026 (push w2036 (push w2046 (push w1742 (push w1887 emptyBook)))))))
def g2066 : Family := [[0,2,10],[9,10,11,12],[4,8,12],[13,15]]
theorem w2066 : Wins g2066 := branching (S:=[g73,g1714,g2039,g415,g1887]) (c:=[10,0,10,0,268,0,0,0,268,10,524,10,778,1039,0,1037,0]) (by decide +kernel) (push w73 (push w1714 (push w2039 (push w415 (push w1887 emptyBook)))))
def g2067 : Family := [[5,7,8],[0,2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,15,16]]
theorem w2067 : Wins g2067 := branching (S:=[g287,g1310,g1770,g1889,g2010,g2019,g2028,g2040,g2048,g2055,g2061,g2065,g2066]) (c:=[10,0,263,0,519,775,0,1036,1287,1543,1799,2055,2311,2567,0,2823,3079]) (by decide +kernel) (push w287 (push w1310 (push w1770 (push w1889 (push w2010 (push w2019 (push w2028 (push w2040 (push w2048 (push w2055 (push w2061 (push w2065 (push w2066 emptyBook)))))))))))))
def g2068 : Family := [[0,2,10],[9,10,11,12],[4,8,12],[13,14]]
theorem w2068 : Wins g2068 := branching (S:=[g76,g1491,g2041,g417,g1887]) (c:=[10,0,10,0,268,0,0,0,268,10,524,10,778,1038,1037,0,0]) (by decide +kernel) (push w76 (push w1491 (push w2041 (push w417 (push w1887 emptyBook)))))
def g2069 : Family := [[5,7,8],[0,2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,16]]
theorem w2069 : Wins g2069 := branching (S:=[g289,g1311,g1772,g1890,g2011,g2020,g2029,g2042,g2049,g2056,g2062,g2065,g2068]) (c:=[10,0,263,0,519,775,0,1036,1287,1543,1799,2055,2311,2567,2823,0,3079]) (by decide +kernel) (push w289 (push w1311 (push w1772 (push w1890 (push w2011 (push w2020 (push w2029 (push w2042 (push w2049 (push w2056 (push w2062 (push w2065 (push w2068 emptyBook)))))))))))))
def g2070 : Family := [[5,7,8],[0,2,10],[7,10,13],[13,14,15]]
theorem w2070 : Wins g2070 := branching (S:=[g81,g1425,g327,g1487,g1488,g2030]) (c:=[10,0,10,0,0,263,0,522,263,0,775,0,0,1031,1293,1293,0]) (by decide +kernel) (push w81 (push w1425 (push w327 (push w1487 (push w1488 (push w2030 emptyBook))))))
def g2071 : Family := [[5,7,8],[0,2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w2071 : Wins g2071 := branching (S:=[g291,g1312,g2070,g1891,g2012,g2021,g2031,g2043,g2057,g2063,g2066,g2068]) (c:=[10,0,263,0,524,775,0,1036,1287,1548,1799,1548,2055,2311,2567,2823,0]) (by decide +kernel) (push w291 (push w1312 (push w2070 (push w1891 (push w2012 (push w2021 (push w2031 (push w2043 (push w2057 (push w2063 (push w2066 (push w2068 emptyBook))))))))))))
def g2072 : Family := [[0,3,8],[5,7,8],[3,9],[0,2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w2072 : Wins g2072 := branching (S:=[g292,g1313,g1493,g1774,g1892,g2013,g2022,g2032,g2044,g2050,g2058,g2064,g2067,g2069,g2071]) (c:=[3,0,259,521,775,1031,0,1283,1539,1795,2051,2307,2567,2823,3075,3331,3587]) (by decide +kernel) (push w292 (push w1313 (push w1493 (push w1774 (push w1892 (push w2013 (push w2022 (push w2032 (push w2044 (push w2050 (push w2058 (push w2064 (push w2067 (push w2069 (push w2071 emptyBook)))))))))))))))
def g2073 : Family := [[2,12],[9,10,11,12],[4,10,13],[4,12,16],[13,14,15,16]]
theorem w2073 : Wins g2073 := branching (S:=[g31,g202,g32,g1901,g138,g36,g38,g39]) (c:=[0,0,12,0,268,0,0,0,0,12,524,12,770,1036,1292,1548,1804]) (by decide +kernel) (push w31 (push w202 (push w32 (push w1901 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g2074 : Family := [[5,6],[0,2,6,10],[4,10,13],[13,14,15,16]]
theorem w2074 : Wins g2074 := branching (S:=[g31,g202,g1934,g32,g138,g36,g38,g39]) (c:=[6,0,6,0,262,6,517,0,0,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w31 (push w202 (push w1934 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g2075 : Family := [[5,6],[0,2,6],[14,15,16]]
theorem w2075 : Wins g2075 := branching (S:=[g5,g1767,g35,g37,g10]) (c:=[6,0,6,0,0,6,261,0,0,0,0,0,0,0,518,774,1030]) (by decide +kernel) (push w5 (push w1767 (push w35 (push w37 (push w10 emptyBook)))))
def g2076 : Family := [[5,6],[0,2,6],[4,13],[13,14,15,16]]
theorem w2076 : Wins g2076 := branching (S:=[g32,g1784,g1980,g2075,g322,g124,g328]) (c:=[6,0,6,0,269,6,517,0,0,0,0,0,0,772,1030,1286,1542]) (by decide +kernel) (push w32 (push w1784 (push w1980 (push w2075 (push w322 (push w124 (push w328 emptyBook)))))))
def g2077 : Family := [[5,6],[9,11]]
theorem w2077 : Wins g2077 := branching (S:=[g4,g195]) (c:=[0,0,0,0,0,6,5,0,0,267,0,265,0,0,0,0,0]) (by decide +kernel) (push w4 (push w195 emptyBook))
def g2078 : Family := [[5,6],[9,10,11],[10,13]]
theorem w2078 : Wins g2078 := branching (S:=[g654,g195,g2077]) (c:=[0,0,0,0,0,6,5,0,0,266,525,266,0,266,0,0,0]) (by decide +kernel) (push w654 (push w195 (push w2077 emptyBook)))
def g2079 : Family := [[5,6],[10,11],[13,14,15,16]]
theorem w2079 : Wins g2079 := branching (S:=[g142,g194,g1010,g1014,g1018,g419]) (c:=[0,0,0,0,0,6,5,0,0,0,267,266,0,517,773,1029,1285]) (by decide +kernel) (push w142 (push w194 (push w1010 (push w1014 (push w1018 (push w419 emptyBook))))))
def g2080 : Family := [[5,6],[9,11],[13,14,15,16]]
theorem w2080 : Wins g2080 := branching (S:=[g152,g194,g1652,g1653,g1654,g54]) (c:=[0,0,0,0,0,6,5,0,0,267,0,265,0,517,773,1029,1285]) (by decide +kernel) (push w152 (push w194 (push w1652 (push w1653 (push w1654 (push w54 emptyBook))))))
def g2081 : Family := [[9,10],[13,15,16]]
theorem w2081 : Wins g2081 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,265,0,521,777]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g2082 : Family := [[9,10],[13,14,16]]
theorem w2082 : Wins g2082 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,265,521,0,777]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g2083 : Family := [[5,6],[9,10],[13,14,15,16]]
theorem w2083 : Wins g2083 := branching (S:=[g274,g194,g1907,g2081,g2082,g1905]) (c:=[0,0,0,0,0,6,5,0,0,266,265,0,0,517,773,1029,1285]) (by decide +kernel) (push w274 (push w194 (push w1907 (push w2081 (push w2082 (push w1905 emptyBook))))))
def g2084 : Family := [[5,6],[9,10,11],[14,15,16]]
theorem w2084 : Wins g2084 := branching (S:=[g166,g1010,g1652,g1907,g1911,g1909,g420]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,0,1029,1285,1541]) (by decide +kernel) (push w166 (push w1010 (push w1652 (push w1907 (push w1911 (push w1909 (push w420 emptyBook)))))))
def g2085 : Family := [[9,10,11],[13,16]]
theorem w2085 : Wins g2085 := branching (S:=[g112,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,272,0,0,269]) (by decide +kernel) (push w112 (push w165 emptyBook))
def g2086 : Family := [[5,6],[9,10,11],[13,15,16]]
theorem w2086 : Wins g2086 := branching (S:=[g167,g1014,g1653,g2081,g1911,g2085,g421]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,1029,0,1285,1541]) (by decide +kernel) (push w167 (push w1014 (push w1653 (push w2081 (push w1911 (push w2085 (push w421 emptyBook)))))))
def g2087 : Family := [[5,6],[9,10,11],[13,14,16]]
theorem w2087 : Wins g2087 := branching (S:=[g168,g1018,g1654,g2082,g1909,g2085,g422]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,1029,1285,0,1541]) (by decide +kernel) (push w168 (push w1018 (push w1654 (push w2082 (push w1909 (push w2085 (push w422 emptyBook)))))))
def g2088 : Family := [[5,6],[9,10,11],[13,14,15]]
theorem w2088 : Wins g2088 := branching (S:=[g169,g419,g54,g1905,g420,g421,g422]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,1029,1285,1541,0]) (by decide +kernel) (push w169 (push w419 (push w54 (push w1905 (push w420 (push w421 (push w422 emptyBook)))))))
def g2089 : Family := [[5,6],[9,10,11],[4,10,13],[4,16],[13,14,15,16]]
theorem w2089 : Wins g2089 := branching (S:=[g2078,g1901,g2079,g2080,g2083,g2084,g2086,g2087,g2088]) (c:=[0,0,0,0,16,262,261,0,0,516,772,1028,0,1284,1540,1796,2052]) (by decide +kernel) (push w2078 (push w1901 (push w2079 (push w2080 (push w2083 (push w2084 (push w2086 (push w2087 (push w2088 emptyBook)))))))))
def g2090 : Family := [[0,2,10],[4,10],[14,15,16]]
theorem w2090 : Wins g2090 := branching (S:=[g5,g1767,g35,g37,g10]) (c:=[10,0,10,0,10,0,0,0,0,0,260,0,0,0,522,778,1034]) (by decide +kernel) (push w5 (push w1767 (push w35 (push w37 (push w10 emptyBook)))))
def g2091 : Family := [[4,10],[15,16]]
theorem w2091 : Wins g2091 := branching (S:=[g35,g93]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w93 emptyBook))
def g2092 : Family := [[5,6],[0,2,6,10],[4,10],[14,15,16]]
theorem w2092 : Wins g2092 := branching (S:=[g138,g315,g2090,g2075,g2091,g1222,g842]) (c:=[6,0,6,0,266,6,517,0,0,0,772,0,0,0,1030,1286,1542]) (by decide +kernel) (push w138 (push w315 (push w2090 (push w2075 (push w2091 (push w1222 (push w842 emptyBook)))))))
def g2093 : Family := [[5,6],[0,2,6,10],[4,10,13],[13,15,16]]
theorem w2093 : Wins g2093 := branching (S:=[g36,g1785,g1982,g322,g2091]) (c:=[6,0,6,0,269,6,517,0,0,0,774,0,0,1030,0,269,269]) (by decide +kernel) (push w36 (push w1785 (push w1982 (push w322 (push w2091 emptyBook)))))
def g2094 : Family := [[5,6],[0,2,6,10],[4,10,13],[13,14,16]]
theorem w2094 : Wins g2094 := branching (S:=[g38,g1785,g1983,g124,g1222]) (c:=[6,0,6,0,269,6,517,0,0,0,774,0,0,1030,269,0,269]) (by decide +kernel) (push w38 (push w1785 (push w1983 (push w124 (push w1222 emptyBook)))))
def g2095 : Family := [[5,6],[0,2,6,10],[4,10,13],[13,14,15]]
theorem w2095 : Wins g2095 := branching (S:=[g39,g1785,g1984,g328,g842]) (c:=[6,0,6,0,269,6,517,0,0,0,774,0,0,1030,269,269,0]) (by decide +kernel) (push w39 (push w1785 (push w1984 (push w328 (push w842 emptyBook)))))
def g2096 : Family := [[5,6],[0,2,6,10],[2,12],[9,10,11,12],[4,10,13],[4,12,16],[13,14,15,16]]
theorem w2096 : Wins g2096 := branching (S:=[g293,g1318,g1786,g2073,g1985,g2074,g2076,g2089,g2092,g2093,g2094,g2095]) (c:=[12,0,268,0,524,774,1029,0,0,1292,1548,1292,1794,2060,2316,2572,2828]) (by decide +kernel) (push w293 (push w1318 (push w1786 (push w2073 (push w1985 (push w2074 (push w2076 (push w2089 (push w2092 (push w2093 (push w2094 (push w2095 emptyBook))))))))))))
def g2097 : Family := [[5,6,8],[0,2,6],[14,15,16]]
theorem w2097 : Wins g2097 := branching (S:=[g5,g596,g35,g37,g10]) (c:=[6,0,6,0,0,6,256,0,6,0,0,0,0,0,518,774,1030]) (by decide +kernel) (push w5 (push w596 (push w35 (push w37 (push w10 emptyBook)))))
def g2098 : Family := [[5,6,8],[0,2,6],[4,13],[13,14,15,16]]
theorem w2098 : Wins g2098 := branching (S:=[g32,g1787,g1782,g2097]) (c:=[6,0,6,0,269,6,525,0,6,0,0,0,0,772,269,269,269]) (by decide +kernel) (push w32 (push w1787 (push w1782 (push w2097 emptyBook))))
def g2099 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,14,15,16]]
theorem w2099 : Wins g2099 := branching (S:=[g31,g30,g28,g1787,g34,g1788]) (c:=[6,0,6,0,266,6,522,0,6,0,781,0,0,1034,1293,1293,1293]) (by decide +kernel) (push w31 (push w30 (push w28 (push w1787 (push w34 (push w1788 emptyBook))))))
def g2100 : Family := [[5,6,8],[8,16]]
theorem w2100 : Wins g2100 := branching (S:=[[],g195]) (c:=[0,0,0,0,0,8,8,0,272,0,0,0,0,0,0,0,8]) (by decide +kernel) (push noGoals (push w195 emptyBook))
def g2101 : Family := [[5,6,8],[4,13],[4,8,16],[13,14,15,16]]
theorem w2101 : Wins g2101 := branching (S:=[g2100,g603,g28,g194,g34,g197,g198,g199]) (c:=[0,0,0,0,13,260,516,0,772,0,0,0,0,1028,1284,1540,1796]) (by decide +kernel) (push w2100 (push w603 (push w28 (push w194 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g2102 : Family := [[5,6,8],[4,8,16],[13,15,16]]
theorem w2102 : Wins g2102 := branching (S:=[g6,g195,g33,g12]) (c:=[0,0,0,0,8,8,8,0,272,0,0,0,0,528,0,528,776]) (by decide +kernel) (push w6 (push w195 (push w33 (push w12 emptyBook))))
def g2103 : Family := [[5,6,8],[4,8,16],[13,14,16]]
theorem w2103 : Wins g2103 := branching (S:=[g7,g195,g33,g14]) (c:=[0,0,0,0,8,8,8,0,272,0,0,0,0,528,528,0,776]) (by decide +kernel) (push w7 (push w195 (push w33 (push w14 emptyBook))))
def g2104 : Family := [[5,6,8],[10,11],[13,14,15]]
theorem w2104 : Wins g2104 := branching (S:=[g419,g199,g319,g632,g633]) (c:=[0,0,0,0,0,6,5,0,5,0,267,266,0,522,778,1034,0]) (by decide +kernel) (push w419 (push w199 (push w319 (push w632 (push w633 emptyBook)))))
def g2105 : Family := [[5,6,8],[10,11],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w2105 : Wins g2105 := branching (S:=[g196,g1998,g2079,g2101,g308,g316,g2102,g2103,g2104]) (c:=[0,0,0,0,10,264,264,0,516,0,779,1034,0,1290,1546,1802,2052]) (by decide +kernel) (push w196 (push w1998 (push w2079 (push w2101 (push w308 (push w316 (push w2102 (push w2103 (push w2104 emptyBook)))))))))
def g2106 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,15,16]]
theorem w2106 : Wins g2106 := branching (S:=[g36,g1788,g321,g1787,g317]) (c:=[6,0,6,0,269,6,522,0,6,0,781,0,0,1034,0,269,269]) (by decide +kernel) (push w36 (push w1788 (push w321 (push w1787 (push w317 emptyBook)))))
def g2107 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,14,16]]
theorem w2107 : Wins g2107 := branching (S:=[g38,g1788,g325,g1787,g318]) (c:=[6,0,6,0,269,6,522,0,6,0,781,0,0,1034,269,0,269]) (by decide +kernel) (push w38 (push w1788 (push w325 (push w1787 (push w318 emptyBook)))))
def g2108 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,14,15]]
theorem w2108 : Wins g2108 := branching (S:=[g39,g1788,g327,g1787,g319]) (c:=[6,0,6,0,269,6,522,0,6,0,781,0,0,1034,269,269,0]) (by decide +kernel) (push w39 (push w1788 (push w327 (push w1787 (push w319 emptyBook)))))
def g2109 : Family := [[5,6,8],[0,2,6,10],[2,12],[10,11,12],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2109 : Wins g2109 := branching (S:=[g294,g1319,g1789,g1935,g1986,g2074,g2098,g2099,g2105,g320,g2106,g2107,g2108]) (c:=[12,0,268,0,524,780,1036,0,1292,0,1548,1804,2050,2314,2572,2828,3084]) (by decide +kernel) (push w294 (push w1319 (push w1789 (push w1935 (push w1986 (push w2074 (push w2098 (push w2099 (push w2105 (push w320 (push w2106 (push w2107 (push w2108 emptyBook)))))))))))))
def g2110 : Family := [[5,6,8],[2,6],[14,15,16]]
theorem w2110 : Wins g2110 := branching (S:=[g5,g596,g35,g37,g10]) (c:=[0,0,6,0,0,6,258,0,6,0,0,0,0,0,518,774,1030]) (by decide +kernel) (push w5 (push w596 (push w35 (push w37 (push w10 emptyBook)))))
def g2111 : Family := [[5,6,8],[2,6],[4,13],[13,14,15,16]]
theorem w2111 : Wins g2111 := branching (S:=[g32,g1775,g1299,g2110,g322,g124,g328]) (c:=[0,0,6,0,269,6,514,0,6,0,0,0,0,772,1030,1286,1542]) (by decide +kernel) (push w32 (push w1775 (push w1299 (push w2110 (push w322 (push w124 (push w328 emptyBook)))))))
def g2112 : Family := [[5,8],[0,2],[14,15,16]]
theorem w2112 : Wins g2112 := branching (S:=[g596,g1767,g913,g914,g815]) (c:=[2,0,0,0,0,264,0,0,261,0,0,0,0,0,512,768,1024]) (by decide +kernel) (push w596 (push w1767 (push w913 (push w914 (push w815 emptyBook)))))
def g2113 : Family := [[5,8],[0,2],[4,13],[13,14,15,16]]
theorem w2113 : Wins g2113 := branching (S:=[g1299,g1782,g1980,g2112]) (c:=[2,0,0,0,269,520,0,0,517,0,0,0,0,772,269,269,269]) (by decide +kernel) (push w1299 (push w1782 (push w1980 (push w2112 emptyBook))))
def g2114 : Family := [[5,6,8],[0,2,6],[15,16]]
theorem w2114 : Wins g2114 := branching (S:=[g35,g913,g1787]) (c:=[6,0,6,0,0,6,256,0,6,0,0,0,0,0,0,528,527]) (by decide +kernel) (push w35 (push w913 (push w1787 emptyBook)))
def g2115 : Family := [[5,6,8],[0,2,6],[14,16]]
theorem w2115 : Wins g2115 := branching (S:=[g37,g914,g1787]) (c:=[6,0,6,0,0,6,256,0,6,0,0,0,0,0,528,0,526]) (by decide +kernel) (push w37 (push w914 (push w1787 emptyBook)))
def g2116 : Family := [[5,6,8],[0,2,6],[14,15]]
theorem w2116 : Wins g2116 := branching (S:=[g10,g815,g1787]) (c:=[6,0,6,0,0,6,256,0,6,0,0,0,0,0,527,526,0]) (by decide +kernel) (push w10 (push w815 (push w1787 emptyBook)))
def g2117 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6],[3,11,15],[14,15,16]]
theorem w2117 : Wins g2117 := branching (S:=[g2110,g1321,g1637,g2112,g2075,g2097,g2114,g2115,g2116]) (c:=[3,0,262,518,0,262,771,0,1027,1283,0,1283,0,0,1539,1795,2051]) (by decide +kernel) (push w2110 (push w1321 (push w1637 (push w2112 (push w2075 (push w2097 (push w2114 (push w2115 (push w2116 emptyBook)))))))))
def g2118 : Family := [[5,6,8],[0,2,6],[4,13],[13,15,16]]
theorem w2118 : Wins g2118 := branching (S:=[g322,g1787,g1782,g2114]) (c:=[6,0,6,0,269,6,525,0,6,0,0,0,0,772,0,269,269]) (by decide +kernel) (push w322 (push w1787 (push w1782 (push w2114 emptyBook))))
def g2119 : Family := [[5,6,8],[0,2,6],[4,13],[13,14,16]]
theorem w2119 : Wins g2119 := branching (S:=[g124,g1787,g1782,g2115]) (c:=[6,0,6,0,269,6,525,0,6,0,0,0,0,772,269,0,269]) (by decide +kernel) (push w124 (push w1787 (push w1782 (push w2115 emptyBook))))
def g2120 : Family := [[5,6,8],[0,2,6],[4,13],[13,14,15]]
theorem w2120 : Wins g2120 := branching (S:=[g328,g1787,g1782,g2116]) (c:=[6,0,6,0,269,6,525,0,6,0,0,0,0,772,269,269,0]) (by decide +kernel) (push w328 (push w1787 (push w1782 (push w2116 emptyBook))))
def g2121 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6],[4,13],[3,11,15],[13,14,15,16]]
theorem w2121 : Wins g2121 := branching (S:=[g2111,g1322,g1639,g1790,g2113,g2076,g2098,g2117,g2118,g2119,g2120]) (c:=[3,0,262,518,781,262,1027,0,1283,1539,0,1539,0,1796,2051,2307,2563]) (by decide +kernel) (push w2111 (push w1322 (push w1639 (push w1790 (push w2113 (push w2076 (push w2098 (push w2117 (push w2118 (push w2119 (push w2120 emptyBook)))))))))))
def g2122 : Family := [[5,6,8],[9,10],[13,14,15]]
theorem w2122 : Wins g2122 := branching (S:=[g1905,g199,g319,g632,g633]) (c:=[0,0,0,0,0,6,5,0,5,266,265,0,0,521,777,1033,0]) (by decide +kernel) (push w1905 (push w199 (push w319 (push w632 (push w633 emptyBook)))))
def g2123 : Family := [[5,6,8],[9,10],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w2123 : Wins g2123 := branching (S:=[g196,g1999,g2083,g308,g2101,g316,g2102,g2103,g2122]) (c:=[0,0,0,0,10,264,264,0,516,778,1033,0,0,1290,1546,1802,2052]) (by decide +kernel) (push w196 (push w1999 (push w2083 (push w308 (push w2101 (push w316 (push w2102 (push w2103 (push w2122 emptyBook)))))))))
def g2124 : Family := [[5,6,8],[0,2,6,10],[2,12],[9,10,12],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2124 : Wins g2124 := branching (S:=[g294,g1319,g1789,g1935,g1986,g2074,g2099,g2098,g2123,g320,g2106,g2107,g2108]) (c:=[12,0,268,0,524,780,1036,0,1292,1548,1804,0,2050,2314,2572,2828,3084]) (by decide +kernel) (push w294 (push w1319 (push w1789 (push w1935 (push w1986 (push w2074 (push w2099 (push w2098 (push w2123 (push w320 (push w2106 (push w2107 (push w2108 emptyBook)))))))))))))
def g2125 : Family := [[3,6],[3,11,15],[13,14,15,16]]
theorem w2125 : Wins g2125 := branching (S:=[g106,g3,g5,g6,g7,g0]) (c:=[0,0,0,6,0,0,259,0,0,0,0,259,0,515,771,1027,1283]) (by decide +kernel) (push w106 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2126 : Family := [[3,6,9],[9,11],[3,11,15]]
theorem w2126 : Wins g2126 := branching (S:=[g91,g733,g1286,g847,g1251]) (c:=[0,0,0,9,0,0,265,0,0,523,0,777,0,0,0,1035,0]) (by decide +kernel) (push w91 (push w733 (push w1286 (push w847 (push w1251 emptyBook)))))
def g2127 : Family := [[3,6,9],[3,15],[13,14,15,16]]
theorem w2127 : Wins g2127 := branching (S:=[g127,g3,g5,g6,g7,g0]) (c:=[0,0,0,15,0,0,259,0,0,259,0,0,0,515,771,1027,1283]) (by decide +kernel) (push w127 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2128 : Family := [[3,6,9],[3,11,15],[14,15,16]]
theorem w2128 : Wins g2128 := branching (S:=[g127,g5,g1251,g37]) (c:=[0,0,0,15,0,0,259,0,0,259,0,259,0,0,527,771,527]) (by decide +kernel) (push w127 (push w5 (push w1251 (push w37 emptyBook))))
def g2129 : Family := [[3,6,9],[3,11,15],[13,15,16]]
theorem w2129 : Wins g2129 := branching (S:=[g127,g6,g1251,g112]) (c:=[0,0,0,15,0,0,259,0,0,259,0,259,0,527,0,771,527]) (by decide +kernel) (push w127 (push w6 (push w1251 (push w112 emptyBook))))
def g2130 : Family := [[9,10,11],[10,13],[13,14,16]]
theorem w2130 : Wins g2130 := branching (S:=[g7,g4,g37,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,269,10,0,522,781,0,781]) (by decide +kernel) (push w7 (push w4 (push w37 (push w165 emptyBook))))
def g2131 : Family := [[3,6,9],[9,10,11],[10,13],[3,11,15],[13,14,15,16]]
theorem w2131 : Wins g2131 := branching (S:=[g120,g306,g2125,g2126,g2127,g2128,g2129,g2130,g1865]) (c:=[0,0,0,9,0,0,259,0,0,522,781,1034,0,1290,1546,1795,2058]) (by decide +kernel) (push w120 (push w306 (push w2125 (push w2126 (push w2127 (push w2128 (push w2129 (push w2130 (push w1865 emptyBook)))))))))
def g2132 : Family := [[3,6,9],[3,11,15],[13,14,15,16]]
theorem w2132 : Wins g2132 := branching (S:=[g127,g3,g5,g6,g7,g0]) (c:=[0,0,0,15,0,0,259,0,0,259,0,259,0,515,771,1027,1283]) (by decide +kernel) (push w127 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2133 : Family := [[4,13],[3,11,15],[13,14,15,16]]
theorem w2133 : Wins g2133 := branching (S:=[g91,g733,g847,g746,g738]) (c:=[0,0,0,13,269,0,0,0,0,0,0,525,0,772,269,1037,269]) (by decide +kernel) (push w91 (push w733 (push w847 (push w746 (push w738 emptyBook)))))
def g2134 : Family := [[3,6,9],[9,10,11],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2134 : Wins g2134 := branching (S:=[g94,g2132,g254,g1998,g2133,g1999,g2128,g2001,g2002,g2003]) (c:=[0,0,0,9,266,0,515,0,0,771,1033,1283,0,1546,1795,2051,2307]) (by decide +kernel) (push w94 (push w2132 (push w254 (push w1998 (push w2133 (push w1999 (push w2128 (push w2001 (push w2002 (push w2003 emptyBook))))))))))
def g2135 : Family := [[5,6,8],[9,11],[8,16]]
theorem w2135 : Wins g2135 := branching (S:=[g4,g2077,g2100]) (c:=[0,0,0,0,0,8,8,0,272,523,0,521,0,0,0,0,8]) (by decide +kernel) (push w4 (push w2077 (push w2100 emptyBook)))
def g2136 : Family := [[6,8],[9,11],[13,14,15,16]]
theorem w2136 : Wins g2136 := branching (S:=[g152,g603,g1652,g1653,g1654,g54]) (c:=[0,0,0,0,0,0,8,0,6,267,0,265,0,518,774,1030,1286]) (by decide +kernel) (push w152 (push w603 (push w1652 (push w1653 (push w1654 (push w54 emptyBook))))))
def g2137 : Family := [[5,6,8],[9,11],[14,15,16]]
theorem w2137 : Wins g2137 := branching (S:=[g1652,g34,g317,g318,g319]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,0,0,521,777,1033]) (by decide +kernel) (push w1652 (push w34 (push w317 (push w318 (push w319 emptyBook)))))
def g2138 : Family := [[5,6,8],[9,11],[13,15,16]]
theorem w2138 : Wins g2138 := branching (S:=[g1653,g197,g317,g883,g632]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,0,521,0,777,1033]) (by decide +kernel) (push w1653 (push w197 (push w317 (push w883 (push w632 emptyBook)))))
def g2139 : Family := [[5,6,8],[9,11],[13,14,16]]
theorem w2139 : Wins g2139 := branching (S:=[g1654,g198,g318,g883,g633]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,0,521,777,0,1033]) (by decide +kernel) (push w1654 (push w198 (push w318 (push w883 (push w633 emptyBook)))))
def g2140 : Family := [[5,6,8],[9,11],[13,14,15]]
theorem w2140 : Wins g2140 := branching (S:=[g54,g199,g319,g632,g633]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,0,521,777,1033,0]) (by decide +kernel) (push w54 (push w199 (push w319 (push w632 (push w633 emptyBook)))))
def g2141 : Family := [[5,6,8],[9,11],[4,13],[4,8,16],[13,14,15,16]]
theorem w2141 : Wins g2141 := branching (S:=[g2135,g2136,g1992,g2080,g2101,g2137,g2138,g2139,g2140]) (c:=[0,0,0,0,13,260,516,0,772,1035,0,1033,0,1284,1540,1796,2052]) (by decide +kernel) (push w2135 (push w2136 (push w1992 (push w2080 (push w2101 (push w2137 (push w2138 (push w2139 (push w2140 emptyBook)))))))))
def g2142 : Family := [[5,6,8],[8,16],[14,15,16]]
theorem w2142 : Wins g2142 := branching (S:=[g5,g195,g33,g10]) (c:=[0,0,0,0,0,8,8,0,272,0,0,0,0,0,528,528,776]) (by decide +kernel) (push w5 (push w195 (push w33 (push w10 emptyBook))))
def g2143 : Family := [[6,8],[9,10,11],[14,15,16]]
theorem w2143 : Wins g2143 := branching (S:=[g166,g1010,g1652,g1907,g1911,g1909,g420]) (c:=[0,0,0,0,0,0,8,0,6,262,518,774,0,0,1030,1286,1542]) (by decide +kernel) (push w166 (push w1010 (push w1652 (push w1907 (push w1911 (push w1909 (push w420 emptyBook)))))))
def g2144 : Family := [[5,6,8],[9,10,11],[15,16]]
theorem w2144 : Wins g2144 := branching (S:=[g1911,g317,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,0,0,528,527]) (by decide +kernel) (push w1911 (push w317 (push w309 emptyBook)))
def g2145 : Family := [[5,6,8],[9,10,11],[14,16]]
theorem w2145 : Wins g2145 := branching (S:=[g1909,g318,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,0,528,0,526]) (by decide +kernel) (push w1909 (push w318 (push w309 emptyBook)))
def g2146 : Family := [[5,6,8],[9,10,11],[14,15]]
theorem w2146 : Wins g2146 := branching (S:=[g420,g319,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,0,527,526,0]) (by decide +kernel) (push w420 (push w319 (push w309 emptyBook)))
def g2147 : Family := [[5,6,8],[9,10,11],[4,10],[4,8,16],[14,15,16]]
theorem w2147 : Wins g2147 := branching (S:=[g2142,g2143,g2000,g2084,g316,g2137,g2144,g2145,g2146]) (c:=[0,0,0,0,10,260,516,0,772,1034,1284,1034,0,0,1540,1796,2052]) (by decide +kernel) (push w2142 (push w2143 (push w2000 (push w2084 (push w316 (push w2137 (push w2144 (push w2145 (push w2146 emptyBook)))))))))
def g2148 : Family := [[9,10,11],[10,13],[13,15,16]]
theorem w2148 : Wins g2148 := branching (S:=[g6,g4,g35,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,269,10,0,522,0,781,781]) (by decide +kernel) (push w6 (push w4 (push w35 (push w165 emptyBook))))
def g2149 : Family := [[5,6],[9,10,11]]
theorem w2149 : Wins g2149 := branching (S:=[g165,g452,g4,g1225]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,0,0,0,0]) (by decide +kernel) (push w165 (push w452 (push w4 (push w1225 emptyBook))))
def g2150 : Family := [[5,6,8],[9,10,11],[4,8,16]]
theorem w2150 : Wins g2150 := branching (S:=[g165,g2149,g452,g4,g1225]) (c:=[0,0,0,0,8,8,8,0,260,520,776,1032,0,0,0,0,8]) (by decide +kernel) (push w165 (push w2149 (push w452 (push w4 (push w1225 emptyBook)))))
def g2151 : Family := [[5,6,8],[9,10,11],[13,15]]
theorem w2151 : Wins g2151 := branching (S:=[g421,g632,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,527,0,525,0]) (by decide +kernel) (push w421 (push w632 (push w309 emptyBook)))
def g2152 : Family := [[5,6,8],[9,10,11],[4,10,13],[4,8,16],[13,15,16]]
theorem w2152 : Wins g2152 := branching (S:=[g2148,g2001,g2086,g2102,g2138,g2144,g2150,g2151]) (c:=[0,0,0,0,8,264,264,0,516,778,1028,778,0,1284,0,1549,1796]) (by decide +kernel) (push w2148 (push w2001 (push w2086 (push w2102 (push w2138 (push w2144 (push w2150 (push w2151 emptyBook))))))))
def g2153 : Family := [[5,6,8],[9,10,11],[13,14]]
theorem w2153 : Wins g2153 := branching (S:=[g422,g633,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,526,525,0,0]) (by decide +kernel) (push w422 (push w633 (push w309 emptyBook)))
def g2154 : Family := [[5,6,8],[9,10,11],[4,10,13],[4,8,16],[13,14,16]]
theorem w2154 : Wins g2154 := branching (S:=[g2130,g2002,g2087,g2103,g2139,g2145,g2150,g2153]) (c:=[0,0,0,0,8,264,264,0,516,778,1028,778,0,1284,1549,0,1796]) (by decide +kernel) (push w2130 (push w2002 (push w2087 (push w2103 (push w2139 (push w2145 (push w2150 (push w2153 emptyBook))))))))
def g2155 : Family := [[10,11],[4,10,13],[13,14,15]]
theorem w2155 : Wins g2155 := branching (S:=[g0,g328,g10,g12,g14]) (c:=[0,0,0,0,10,0,0,0,0,0,267,10,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w328 (push w10 (push w12 (push w14 emptyBook)))))
def g2156 : Family := [[4,13],[3,11,15],[13,14,15]]
theorem w2156 : Wins g2156 := branching (S:=[g91,g733,g847,g759,g738]) (c:=[0,0,0,13,269,0,0,0,0,0,0,525,0,772,269,1037,0]) (by decide +kernel) (push w91 (push w733 (push w847 (push w759 (push w738 emptyBook)))))
def g2157 : Family := [[9,10],[4,10,13],[13,14,15]]
theorem w2157 : Wins g2157 := branching (S:=[g0,g328,g10,g12,g14]) (c:=[0,0,0,0,10,0,0,0,0,10,265,0,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w328 (push w10 (push w12 (push w14 emptyBook)))))
def g2158 : Family := [[3,6,9],[3,11]]
theorem w2158 : Wins g2158 := branching (S:=[g127,[]]) (c:=[0,0,0,11,0,0,259,0,0,259,0,259,0,0,0,0,0]) (by decide +kernel) (push w127 (push noGoals emptyBook))
def g2159 : Family := [[3,6,9],[3,11,15],[14,15]]
theorem w2159 : Wins g2159 := branching (S:=[g127,g10,g1251,g2158]) (c:=[0,0,0,15,0,0,259,0,0,259,0,527,0,0,527,782,0]) (by decide +kernel) (push w127 (push w10 (push w1251 (push w2158 emptyBook))))
def g2160 : Family := [[3,6,9],[9,10,11],[3,11,15]]
theorem w2160 : Wins g2160 := branching (S:=[g91,g165,g452,g733,g1225]) (c:=[0,0,0,9,0,0,259,0,0,515,777,1027,0,0,0,259,0]) (by decide +kernel) (push w91 (push w165 (push w452 (push w733 (push w1225 emptyBook)))))
def g2161 : Family := [[9,10,11],[4,10]]
theorem w2161 : Wins g2161 := branching (S:=[[],g4]) (c:=[0,0,0,0,10,0,0,0,0,10,260,10,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w4 emptyBook))
def g2162 : Family := [[9,10,11],[4,10,13],[13,14]]
theorem w2162 : Wins g2162 := branching (S:=[g165,g14,g4,g2161]) (c:=[0,0,0,0,13,0,0,0,0,266,525,266,0,782,13,0,0]) (by decide +kernel) (push w165 (push w14 (push w4 (push w2161 emptyBook))))
def g2163 : Family := [[3,6,9],[9,10,11],[4,10,13],[3,11,15],[13,14,15]]
theorem w2163 : Wins g2163 := branching (S:=[g1466,g1865,g2003,g2155,g2156,g2157,g2159,g2160,g2162]) (c:=[0,0,0,9,266,0,515,0,0,771,1033,1283,0,1546,1805,2051,0]) (by decide +kernel) (push w1466 (push w1865 (push w2003 (push w2155 (push w2156 (push w2157 (push w2159 (push w2160 (push w2162 emptyBook)))))))))
def g2164 : Family := [[0,3,8],[5,6,8],[3,6,9],[9,10,11],[4,10,13],[3,11,15],[4,8,16],[13,14,15,16]]
theorem w2164 : Wins g2164 := branching (S:=[g314,g1574,g2131,g2134,g2004,g2089,g2105,g2141,g2123,g2147,g2152,g2154,g2163]) (c:=[3,0,0,265,520,776,1027,0,1283,1539,1795,2051,0,2307,2563,2819,3080]) (by decide +kernel) (push w314 (push w1574 (push w2131 (push w2134 (push w2004 (push w2089 (push w2105 (push w2141 (push w2123 (push w2147 (push w2152 (push w2154 (push w2163 emptyBook)))))))))))))
def g2165 : Family := [[5,6,8],[2,12],[8,12,16],[14,15,16]]
theorem w2165 : Wins g2165 := branching (S:=[g34,g149,g315,g2142,g317,g318,g319]) (c:=[0,0,12,0,0,264,264,0,524,0,0,0,770,0,1036,1292,1548]) (by decide +kernel) (push w34 (push w149 (push w315 (push w2142 (push w317 (push w318 (push w319 emptyBook)))))))
def g2166 : Family := [[6,8],[4,8,16],[14,15,16]]
theorem w2166 : Wins g2166 := branching (S:=[g5,g1598,g35,g37,g10]) (c:=[0,0,0,0,8,0,8,0,262,0,0,0,0,0,520,776,1032]) (by decide +kernel) (push w5 (push w1598 (push w35 (push w37 (push w10 emptyBook)))))
def g2167 : Family := [[6,8],[2,12],[4,8,12,16],[14,15,16]]
theorem w2167 : Wins g2167 := branching (S:=[g611,g149,g1981,g2166,g2006,g916,g2007]) (c:=[0,0,12,0,264,0,264,0,518,0,0,0,770,0,1032,1288,1544]) (by decide +kernel) (push w611 (push w149 (push w1981 (push w2166 (push w2006 (push w916 (push w2007 emptyBook)))))))
def g2168 : Family := [[6,8],[9,11,12],[14,15,16]]
theorem w2168 : Wins g2168 := branching (S:=[g153,g1622,g1647,g1652,g1656,g1657,g1658]) (c:=[0,0,0,0,0,0,8,0,6,262,0,518,774,0,1030,1286,1542]) (by decide +kernel) (push w153 (push w1622 (push w1647 (push w1652 (push w1656 (push w1657 (push w1658 emptyBook)))))))
def g2169 : Family := [[5,6],[9,11,12],[14,15,16]]
theorem w2169 : Wins g2169 := branching (S:=[g153,g1622,g1647,g1652,g1656,g1657,g1658]) (c:=[0,0,0,0,0,6,5,0,0,261,0,517,773,0,1029,1285,1541]) (by decide +kernel) (push w153 (push w1622 (push w1647 (push w1652 (push w1656 (push w1657 (push w1658 emptyBook)))))))
def g2170 : Family := [[5,6,8],[9,11,12],[15,16]]
theorem w2170 : Wins g2170 := branching (S:=[g1656,g317,g301]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,0,0,528,527]) (by decide +kernel) (push w1656 (push w317 (push w301 emptyBook)))
def g2171 : Family := [[5,6,8],[9,11,12],[14,16]]
theorem w2171 : Wins g2171 := branching (S:=[g1657,g318,g301]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,0,528,0,526]) (by decide +kernel) (push w1657 (push w318 (push w301 emptyBook)))
def g2172 : Family := [[5,6,8],[9,11,12],[14,15]]
theorem w2172 : Wins g2172 := branching (S:=[g1658,g319,g301]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,0,527,526,0]) (by decide +kernel) (push w1658 (push w319 (push w301 emptyBook)))
def g2173 : Family := [[5,6,8],[0,2,6],[2,12],[9,11,12],[14,15,16]]
theorem w2173 : Wins g2173 := branching (S:=[g302,g1323,g2168,g1993,g2169,g2097,g2137,g2170,g2171,g2172]) (c:=[2,0,268,0,0,514,770,0,1026,1292,0,1292,1538,0,1794,2050,2306]) (by decide +kernel) (push w302 (push w1323 (push w2168 (push w1993 (push w2169 (push w2097 (push w2137 (push w2170 (push w2171 (push w2172 emptyBook))))))))))
def g2174 : Family := [[5,6],[15,16]]
theorem w2174 : Wins g2174 := branching (S:=[g35,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w195 emptyBook))
def g2175 : Family := [[5,6,8],[4,8]]
theorem w2175 : Wins g2175 := branching (S:=[[],g195]) (c:=[0,0,0,0,8,8,8,0,260,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w195 emptyBook))
def g2176 : Family := [[5,6,8],[4,8,16],[15,16]]
theorem w2176 : Wins g2176 := branching (S:=[g33,g35,g195,g2175]) (c:=[0,0,0,0,16,264,264,0,528,0,0,0,0,0,0,16,783]) (by decide +kernel) (push w33 (push w35 (push w195 (push w2175 emptyBook))))
def g2177 : Family := [[5,6,8],[2,12],[4,8,12]]
theorem w2177 : Wins g2177 := branching (S:=[g33,g137,g195,g2175]) (c:=[0,0,12,0,12,264,264,0,524,0,0,0,770,0,0,0,0]) (by decide +kernel) (push w33 (push w137 (push w195 (push w2175 emptyBook))))
def g2178 : Family := [[5,6,8],[2,12],[4,8,12,16],[15,16]]
theorem w2178 : Wins g2178 := branching (S:=[g317,g2006,g2174,g2176,g690,g2177]) (c:=[0,0,12,0,12,264,264,0,524,0,0,0,770,0,0,1040,1295]) (by decide +kernel) (push w317 (push w2006 (push w2174 (push w2176 (push w690 (push w2177 emptyBook))))))
def g2179 : Family := [[5,6,8],[4,8,16],[14,16]]
theorem w2179 : Wins g2179 := branching (S:=[g33,g37,g195,g2175]) (c:=[0,0,0,0,16,264,264,0,528,0,0,0,0,0,16,0,782]) (by decide +kernel) (push w33 (push w37 (push w195 (push w2175 emptyBook))))
def g2180 : Family := [[5,6,8],[2,12],[4,8,12,16],[14,16]]
theorem w2180 : Wins g2180 := branching (S:=[g318,g916,g920,g2179,g690,g2177]) (c:=[0,0,12,0,12,264,264,0,524,0,0,0,770,0,1040,0,1294]) (by decide +kernel) (push w318 (push w916 (push w920 (push w2179 (push w690 (push w2177 emptyBook))))))
def g2181 : Family := [[5,6,8],[0,2,6,10],[4,10]]
theorem w2181 : Wins g2181 := branching (S:=[g33,g93,g262,g1787]) (c:=[10,0,10,0,10,262,522,0,262,0,772,0,0,0,0,0,0]) (by decide +kernel) (push w33 (push w93 (push w262 (push w1787 emptyBook))))
def g2182 : Family := [[5,6,8],[0,2,6,10],[4,10],[14,15]]
theorem w2182 : Wins g2182 := branching (S:=[g319,g842,g815,g2116,g2181]) (c:=[10,0,10,0,10,262,522,0,262,0,772,0,0,0,1039,1038,0]) (by decide +kernel) (push w319 (push w842 (push w815 (push w2116 (push w2181 emptyBook)))))
def g2183 : Family := [[5,6,8],[0,2,6,10],[2,12],[9,10,11,12],[4,10],[4,8,12,16],[14,15,16]]
theorem w2183 : Wins g2183 := branching (S:=[g320,g1324,g2165,g2167,g2008,g2092,g2173,g2147,g2178,g2180,g2182]) (c:=[10,0,268,0,522,778,1034,0,1292,10,1540,10,1794,0,2058,2314,2572]) (by decide +kernel) (push w320 (push w1324 (push w2165 (push w2167 (push w2008 (push w2092 (push w2173 (push w2147 (push w2178 (push w2180 (push w2182 emptyBook)))))))))))
def g2184 : Family := [[6,8],[0,2,6,10],[4,10,13],[13,15,16]]
theorem w2184 : Wins g2184 := branching (S:=[g36,g1792,g1982,g322,g2091]) (c:=[6,0,6,0,269,0,520,0,6,0,774,0,0,1030,0,269,269]) (by decide +kernel) (push w36 (push w1792 (push w1982 (push w322 (push w2091 emptyBook)))))
def g2185 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,16]]
theorem w2185 : Wins g2185 := branching (S:=[g323,g1325,g1788,g1792,g2009,g1785,g1787,g2181]) (c:=[13,0,269,0,525,781,1037,0,1293,0,1549,0,0,1808,0,0,525]) (by decide +kernel) (push w323 (push w1325 (push w1788 (push w1792 (push w2009 (push w1785 (push w1787 (push w2181 emptyBook))))))))
def g2186 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,15]]
theorem w2186 : Wins g2186 := branching (S:=[g323,g1325,g1788,g1792,g2009,g1785,g1787,g2181]) (c:=[13,0,269,0,525,781,1037,0,1293,0,1549,0,0,1807,0,525,0]) (by decide +kernel) (push w323 (push w1325 (push w1788 (push w1792 (push w2009 (push w1785 (push w1787 (push w2181 emptyBook))))))))
def g2187 : Family := [[5,6,8],[0,2,6,10],[2,12],[9,10,11,12],[4,10,13],[4,8,12,16],[13,15,16]]
theorem w2187 : Wins g2187 := branching (S:=[g324,g1326,g1793,g2184,g2010,g2093,g2106,g2118,g2152,g2178,g2185,g2186]) (c:=[12,0,268,0,524,780,1036,0,1292,1548,1804,1548,2050,2314,0,2572,2828]) (by decide +kernel) (push w324 (push w1326 (push w1793 (push w2184 (push w2010 (push w2093 (push w2106 (push w2118 (push w2152 (push w2178 (push w2185 (push w2186 emptyBook))))))))))))
def g2188 : Family := [[6,8],[0,2,6,10],[4,10,13],[13,14,16]]
theorem w2188 : Wins g2188 := branching (S:=[g38,g1792,g1983,g124,g1222]) (c:=[6,0,6,0,269,0,520,0,6,0,774,0,0,1030,269,0,269]) (by decide +kernel) (push w38 (push w1792 (push w1983 (push w124 (push w1222 emptyBook)))))
def g2189 : Family := [[5,6,8],[0,2,6,10],[4,10,13],[13,14]]
theorem w2189 : Wins g2189 := branching (S:=[g323,g1325,g1788,g1792,g2009,g1785,g1787,g2181]) (c:=[13,0,269,0,525,781,1037,0,1293,0,1549,0,0,1806,525,0,0]) (by decide +kernel) (push w323 (push w1325 (push w1788 (push w1792 (push w2009 (push w1785 (push w1787 (push w2181 emptyBook))))))))
def g2190 : Family := [[5,6,8],[0,2,6,10],[2,12],[9,10,11,12],[4,10,13],[4,8,12,16],[13,14,16]]
theorem w2190 : Wins g2190 := branching (S:=[g326,g1327,g1794,g2188,g2011,g2094,g2107,g2119,g2154,g2180,g2185,g2189]) (c:=[12,0,268,0,524,780,1036,0,1292,1548,1804,1548,2050,2314,2572,0,2828]) (by decide +kernel) (push w326 (push w1327 (push w1794 (push w2188 (push w2011 (push w2094 (push w2107 (push w2119 (push w2154 (push w2180 (push w2185 (push w2189 emptyBook))))))))))))
def g2191 : Family := [[0,8],[4,10,13],[13,14]]
theorem w2191 : Wins g2191 := branching (S:=[g840,g1218,g1221]) (c:=[8,0,0,0,269,0,0,0,0,0,269,0,0,526,269,0,0]) (by decide +kernel) (push w840 (push w1218 (push w1221 emptyBook)))
def g2192 : Family := [[0,8],[4,10,13],[11,15],[13,14,15]]
theorem w2192 : Wins g2192 := branching (S:=[g1466,g1219,g1220,g1221,g2191]) (c:=[8,0,0,0,269,0,0,0,0,0,269,527,0,783,527,1035,0]) (by decide +kernel) (push w1466 (push w1219 (push w1220 (push w1221 (push w2191 emptyBook)))))
def g2193 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6,10],[4,10,13],[3,11,15],[13,14,15]]
theorem w2193 : Wins g2193 := branching (S:=[g329,g1328,g2192,g1795,g1921,g2012,g2095,g2108,g2120,g2182,g2186,g2189]) (c:=[3,0,259,518,771,1030,1283,0,1539,1795,2051,1795,0,2307,2563,2819,0]) (by decide +kernel) (push w329 (push w1328 (push w2192 (push w1795 (push w1921 (push w2012 (push w2095 (push w2108 (push w2120 (push w2182 (push w2186 (push w2189 emptyBook))))))))))))
def g2194 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,2,6,10],[2,12],[9,10,11,12],[4,10,13],[3,11,15],[4,8,12,16],[13,14,15,16]]
theorem w2194 : Wins g2194 := branching (S:=[g330,g1329,g1588,g1796,g1922,g2013,g2096,g2109,g2121,g2124,g2164,g2183,g2187,g2190,g2193]) (c:=[3,0,268,521,780,1030,1283,0,1539,1795,2060,2307,2562,2819,3075,3331,3596]) (by decide +kernel) (push w330 (push w1329 (push w1588 (push w1796 (push w1922 (push w2013 (push w2096 (push w2109 (push w2121 (push w2124 (push w2164 (push w2183 (push w2187 (push w2190 (push w2193 emptyBook)))))))))))))))
def g2195 : Family := [[1,3]]
theorem w2195 : Wins g2195 := branching (S:=[[]]) (c:=[0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2196 : Family := [[1,3,4]]
theorem w2196 : Wins g2196 := branching (S:=[[]]) (c:=[0,3,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2197 : Family := [[1,3,4],[1,11,16],[4,12,16],[13,14,15,16]]
theorem w2197 : Wins g2197 := branching (S:=[g726,g19,g2195,g2196,g46]) (c:=[0,16,0,257,528,0,0,0,0,0,0,784,784,784,784,784,1025]) (by decide +kernel) (push w726 (push w19 (push w2195 (push w2196 (push w46 emptyBook)))))
def g2198 : Family := [[3,6],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w2198 : Wins g2198 := branching (S:=[g1232,g1247,g1335,g1263,g1266,g1269,g1293]) (c:=[0,0,0,6,268,0,3,0,0,0,268,268,528,780,1036,1292,1548]) (by decide +kernel) (push w1232 (push w1247 (push w1335 (push w1263 (push w1266 (push w1269 (push w1293 emptyBook)))))))
def g2199 : Family := [[1,6,11,16],[13,14,15,16]]
theorem w2199 : Wins g2199 := branching (S:=[[],g0]) (c:=[0,16,0,0,0,0,16,0,0,0,0,16,0,16,16,16,257]) (by decide +kernel) (push noGoals (push w0 emptyBook))
end StripBook.Higher.Jagged.Sharp
