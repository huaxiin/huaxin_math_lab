import X04
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g1000 : Family := [[2,4],[10,12],[4,8,12,16],[13,14,15,16]]
theorem w1000 : Wins g1000 := branching (S:=[g141,g969,g994,g995,g996,g997,g998,g999]) (c:=[0,0,4,0,258,0,0,0,4,0,524,0,778,1028,1284,1540,1796]) (by decide +kernel) (push w141 (push w969 (push w994 (push w995 (push w996 (push w997 (push w998 (push w999 emptyBook))))))))
def g1001 : Family := [[4,7,10,13],[4,16],[13,14,15,16]]
theorem w1001 : Wins g1001 := branching (S:=[g500,g3,g5,g109,g0]) (c:=[0,0,0,0,16,0,0,260,0,0,260,0,0,516,784,784,1028]) (by decide +kernel) (push w500 (push w3 (push w5 (push w109 (push w0 emptyBook)))))
def g1002 : Family := [[4,7,13],[4,8,16],[13,14,15,16]]
theorem w1002 : Wins g1002 := branching (S:=[g641,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,13,0,0,260,260,0,0,0,0,516,772,1028,1284]) (by decide +kernel) (push w641 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1003 : Family := [[4,16]]
theorem w1003 : Wins g1003 := branching (S:=[[]]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,4]) (by decide +kernel) (push noGoals emptyBook)
def g1004 : Family := [[7,15],[4,8,16],[13,14,15,16]]
theorem w1004 : Wins g1004 := branching (S:=[g641,g752,g1003,g64,g240]) (c:=[0,0,0,0,15,0,0,271,527,0,0,0,0,271,271,775,1039]) (by decide +kernel) (push w641 (push w752 (push w1003 (push w64 (push w240 emptyBook)))))
def g1005 : Family := [[7,11,15],[4,8,16],[14,15,16]]
theorem w1005 : Wins g1005 := branching (S:=[g970,g752,g971,g240]) (c:=[0,0,0,0,16,0,0,271,16,0,0,271,0,0,271,528,783]) (by decide +kernel) (push w970 (push w752 (push w971 (push w240 emptyBook))))
def g1006 : Family := [[4,7,10,13],[4,8,16],[13,15,16]]
theorem w1006 : Wins g1006 := branching (S:=[g500,g6,g109,g78,g12]) (c:=[0,0,0,0,16,0,0,260,528,0,260,0,0,784,0,528,1028]) (by decide +kernel) (push w500 (push w6 (push w109 (push w78 (push w12 emptyBook)))))
def g1007 : Family := [[4,7,10,13],[4,8,16],[13,14,16]]
theorem w1007 : Wins g1007 := branching (S:=[g500,g7,g109,g78,g14]) (c:=[0,0,0,0,16,0,0,260,528,0,260,0,0,784,528,0,1028]) (by decide +kernel) (push w500 (push w7 (push w109 (push w78 (push w14 emptyBook)))))
def g1008 : Family := [[4,7,10,13],[4,8],[13,14,15]]
theorem w1008 : Wins g1008 := branching (S:=[g206,g0,g10,g12,g14]) (c:=[0,0,0,0,8,0,0,260,260,0,260,0,0,516,772,1028,0]) (by decide +kernel) (push w206 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g1009 : Family := [[10,11],[4,7,10,13],[7,11,15],[4,8,16],[13,14,15,16]]
theorem w1009 : Wins g1009 := branching (S:=[g973,g981,g1001,g1002,g1004,g1005,g1006,g1007,g1008]) (c:=[0,0,0,0,10,0,0,267,523,0,779,1034,0,1290,1547,1803,2059]) (by decide +kernel) (push w973 (push w981 (push w1001 (push w1002 (push w1004 (push w1005 (push w1006 (push w1007 (push w1008 emptyBook)))))))))
def g1010 : Family := [[10,11],[14,15,16]]
theorem w1010 : Wins g1010 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,0,266,522,778]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1011 : Family := [[2,7,12],[10,11,12]]
theorem w1011 : Wins g1011 := branching (S:=[[],g452]) (c:=[0,0,12,0,0,0,0,12,0,0,12,12,258,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g1012 : Family := [[10,11,12],[14,16]]
theorem w1012 : Wins g1012 := branching (S:=[g37,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,0,272,0,270]) (by decide +kernel) (push w37 (push w143 emptyBook))
def g1013 : Family := [[2,7,12],[10,11,12],[7,11,15],[14,15,16]]
theorem w1013 : Wins g1013 := branching (S:=[g144,g149,g990,g996,g1010,g1011,g1012]) (c:=[0,0,7,0,0,0,0,267,0,0,523,775,1031,0,1295,1543,1295]) (by decide +kernel) (push w144 (push w149 (push w990 (push w996 (push w1010 (push w1011 (push w1012 emptyBook)))))))
def g1014 : Family := [[10,11],[13,15,16]]
theorem w1014 : Wins g1014 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,266,0,522,778]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1015 : Family := [[10,11,12],[13,16]]
theorem w1015 : Wins g1015 := branching (S:=[g112,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,272,0,0,269]) (by decide +kernel) (push w112 (push w143 emptyBook))
def g1016 : Family := [[2,7,12],[10,11,12],[7,11,15],[13,15,16]]
theorem w1016 : Wins g1016 := branching (S:=[g145,g286,g991,g997,g1014,g1011,g1015]) (c:=[0,0,7,0,0,0,0,267,0,0,523,775,1031,1295,0,1543,1295]) (by decide +kernel) (push w145 (push w286 (push w991 (push w997 (push w1014 (push w1011 (push w1015 emptyBook)))))))
def g1017 : Family := [[11,12],[13,14,16]]
theorem w1017 : Wins g1017 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,0,12,11,267,523,0,779]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1018 : Family := [[10,11],[13,14,16]]
theorem w1018 : Wins g1018 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,266,522,0,778]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1019 : Family := [[10,11,12],[13,14]]
theorem w1019 : Wins g1019 := branching (S:=[g14,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,270,269,0,0]) (by decide +kernel) (push w14 (push w143 emptyBook))
def g1020 : Family := [[2,4],[10,11,12],[4,8,12,16],[13,14,16]]
theorem w1020 : Wins g1020 := branching (S:=[g146,g976,g1017,g998,g1018,g1012,g1015,g1019]) (c:=[0,0,4,0,258,0,0,0,4,0,516,772,1028,1284,1540,0,1796]) (by decide +kernel) (push w146 (push w976 (push w1017 (push w998 (push w1018 (push w1012 (push w1015 (push w1019 emptyBook))))))))
def g1021 : Family := [[2,7,12],[10,11,12],[7,11,15],[13,14,15]]
theorem w1021 : Wins g1021 := branching (S:=[g147,g290,g192,g999,g419,g1011,g1019]) (c:=[0,0,7,0,0,0,0,267,0,0,523,775,1031,1295,1295,1543,0]) (by decide +kernel) (push w147 (push w290 (push w192 (push w999 (push w419 (push w1011 (push w1019 emptyBook)))))))
def g1022 : Family := [[2,4],[2,7,12],[10,11,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1022 : Wins g1022 := branching (S:=[g965,g978,g985,g987,g993,g1000,g1009,g1013,g1016,g1020,g1021]) (c:=[0,0,4,0,258,0,0,514,772,0,1028,1287,1538,1796,2052,2311,2564]) (by decide +kernel) (push w965 (push w978 (push w985 (push w987 (push w993 (push w1000 (push w1009 (push w1013 (push w1016 (push w1020 (push w1021 emptyBook)))))))))))
def g1023 : Family := [[2,7,12],[10,11,12],[4,7,10,13]]
theorem w1023 : Wins g1023 := branching (S:=[g109,g143,g92,g503,g452]) (c:=[0,0,12,0,263,0,0,524,0,0,780,12,1031,263,0,0,0]) (by decide +kernel) (push w109 (push w143 (push w92 (push w503 (push w452 emptyBook)))))
def g1024 : Family := [[2,7,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w1024 : Wins g1024 := branching (S:=[g18,g1,g190,g986,g20,g23,g24,g25,g192]) (c:=[0,0,7,0,263,0,0,516,772,0,0,0,1031,1287,1543,1799,2052]) (by decide +kernel) (push w18 (push w1 (push w190 (push w986 (push w20 (push w23 (push w24 (push w25 (push w192 emptyBook)))))))))
def g1025 : Family := [[2,7,12],[10,12],[4,7,10,13]]
theorem w1025 : Wins g1025 := branching (S:=[g109,g191,g92,g503,g680]) (c:=[0,0,12,0,266,0,0,524,0,0,780,0,1034,266,0,0,0]) (by decide +kernel) (push w109 (push w191 (push w92 (push w503 (push w680 emptyBook)))))
def g1026 : Family := [[2,7],[4,7,10,13],[4,8,16],[13,14,15,16]]
theorem w1026 : Wins g1026 := branching (S:=[g20,g9,g981,g989,g62,g63,g64,g681]) (c:=[0,0,7,0,263,0,0,514,772,0,7,0,0,1031,1287,1543,1796]) (by decide +kernel) (push w20 (push w9 (push w981 (push w989 (push w62 (push w63 (push w64 (push w681 emptyBook))))))))
def g1027 : Family := [[2,7,12],[10,11,12],[4,7,10]]
theorem w1027 : Wins g1027 := branching (S:=[g143,g137,g128,g191,g452]) (c:=[0,0,7,0,7,0,0,266,0,0,519,778,1031,0,0,0,0]) (by decide +kernel) (push w143 (push w137 (push w128 (push w191 (push w452 emptyBook)))))
def g1028 : Family := [[2,7,12],[14,15]]
theorem w1028 : Wins g1028 := branching (S:=[g10,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,0,271,270,0]) (by decide +kernel) (push w10 (push w191 emptyBook))
def g1029 : Family := [[2,7,12],[4,8,12]]
theorem w1029 : Wins g1029 := branching (S:=[[],g240]) (c:=[0,0,12,0,12,0,0,12,12,0,0,0,258,0,0,0,0]) (by decide +kernel) (push noGoals (push w240 emptyBook))
def g1030 : Family := [[2,7,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w1030 : Wins g1030 := branching (S:=[g79,g206,g39,g192,g681,g1028,g1029]) (c:=[0,0,12,0,268,0,0,524,12,0,772,0,1028,1284,1549,1549,0]) (by decide +kernel) (push w79 (push w206 (push w39 (push w192 (push w681 (push w1028 (push w1029 emptyBook)))))))
def g1031 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w1031 : Wins g1031 := branching (S:=[g504,g656,g465,g1023,g1024,g1025,g1026,g1027,g1030]) (c:=[0,0,12,0,272,0,0,524,784,0,1035,1296,1547,1808,784,784,2059]) (by decide +kernel) (push w504 (push w656 (push w465 (push w1023 (push w1024 (push w1025 (push w1026 (push w1027 (push w1030 emptyBook)))))))))
def g1032 : Family := [[10,11],[4,10,13]]
theorem w1032 : Wins g1032 := branching (S:=[[],g121]) (c:=[0,0,0,0,10,0,0,0,0,0,267,10,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1033 : Family := [[4,13],[4,8,16],[13,14,15,16]]
theorem w1033 : Wins g1033 := branching (S:=[g641,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,13,0,0,0,260,0,0,0,0,516,772,1028,1284]) (by decide +kernel) (push w641 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1034 : Family := [[6,11,16],[4,8,16],[14,15,16]]
theorem w1034 : Wins g1034 := branching (S:=[[],g489]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,0,0,16,16,260]) (by decide +kernel) (push noGoals (push w489 emptyBook))
def g1035 : Family := [[4,10,13],[4,8],[13,14,15]]
theorem w1035 : Wins g1035 := branching (S:=[g568,g0,g10,g12,g14]) (c:=[0,0,0,0,8,0,0,0,260,0,260,0,0,516,772,1028,0]) (by decide +kernel) (push w568 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g1036 : Family := [[10,11],[4,10,13],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w1036 : Wins g1036 := branching (S:=[g624,g981,g1032,g1033,g508,g1034,g1035]) (c:=[0,0,0,0,10,0,267,0,528,0,779,1034,0,1290,528,528,1547]) (by decide +kernel) (push w624 (push w981 (push w1032 (push w1033 (push w508 (push w1034 (push w1035 emptyBook)))))))
def g1037 : Family := [[2,12],[10,11,12],[4,10,13],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w1037 : Wins g1037 := branching (S:=[g486,g485,g465,g487,g488,g1036,g490,g491,g492,g493]) (c:=[0,0,12,0,268,0,524,0,12,0,780,1036,1282,1548,1804,2060,2316]) (by decide +kernel) (push w486 (push w485 (push w465 (push w487 (push w488 (push w1036 (push w490 (push w491 (push w492 (push w493 emptyBook))))))))))
def g1038 : Family := [[2,7],[4,7,13]]
theorem w1038 : Wins g1038 := branching (S:=[[],g121]) (c:=[0,0,7,0,7,0,0,258,0,0,0,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1039 : Family := [[2,7],[10,11],[4,7,10,13]]
theorem w1039 : Wins g1039 := branching (S:=[g452,g1032,g1038,g680]) (c:=[0,0,7,0,7,0,0,258,0,0,523,778,0,7,0,0,0]) (by decide +kernel) (push w452 (push w1032 (push w1038 (push w680 emptyBook))))
def g1040 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w1040 : Wins g1040 := branching (S:=[g505,g502,g1023,g486,g506,g507,g1039,g510,g511,g512,g513]) (c:=[0,0,12,0,268,0,528,780,0,0,1036,1292,1552,1804,2060,2316,2572]) (by decide +kernel) (push w505 (push w502 (push w1023 (push w486 (push w506 (push w507 (push w1039 (push w510 (push w511 (push w512 (push w513 emptyBook)))))))))))
def g1041 : Family := [[2,7],[4,7,13],[4,8,16],[13,14,15,16]]
theorem w1041 : Wins g1041 := branching (S:=[g20,g9,g1033,g989,g62,g63,g64,g681]) (c:=[0,0,7,0,263,0,0,514,772,0,0,0,0,1031,1287,1543,1796]) (by decide +kernel) (push w20 (push w9 (push w1033 (push w989 (push w62 (push w63 (push w64 (push w681 emptyBook))))))))
def g1042 : Family := [[4,7],[6,11,16],[14,15,16]]
theorem w1042 : Wins g1042 := branching (S:=[g483,g398,g489]) (c:=[0,0,0,0,7,0,272,4,0,0,0,272,0,0,272,272,516]) (by decide +kernel) (push w483 (push w398 (push w489 emptyBook)))
def g1043 : Family := [[4,7,13],[6,11,16],[13,15,16]]
theorem w1043 : Wins g1043 := branching (S:=[g481,g503,g398,g484]) (c:=[0,0,0,0,13,0,272,13,0,0,0,272,0,528,0,13,781]) (by decide +kernel) (push w481 (push w503 (push w398 (push w484 emptyBook))))
def g1044 : Family := [[4,7,13],[6,11,16],[13,14,16]]
theorem w1044 : Wins g1044 := branching (S:=[g481,g503,g398,g484]) (c:=[0,0,0,0,13,0,272,13,0,0,0,272,0,528,13,0,781]) (by decide +kernel) (push w481 (push w503 (push w398 (push w484 emptyBook))))
def g1045 : Family := [[2,7,12],[11,12],[4,7,13],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w1045 : Wins g1045 := branching (S:=[g506,g675,g1024,g487,g522,g1041,g1042,g1043,g1044,g548]) (c:=[0,0,12,0,268,0,523,780,12,0,0,1036,1291,1548,1804,2060,2316]) (by decide +kernel) (push w506 (push w675 (push w1024 (push w487 (push w522 (push w1041 (push w1042 (push w1043 (push w1044 (push w548 emptyBook))))))))))
def g1046 : Family := [[2,7],[4,8],[13,14,15]]
theorem w1046 : Wins g1046 := branching (S:=[g65,g681,g413,g415,g417]) (c:=[0,0,7,0,264,0,0,2,260,0,0,0,0,514,770,1026,0]) (by decide +kernel) (push w65 (push w681 (push w413 (push w415 (push w417 emptyBook)))))
def g1047 : Family := [[2,7],[6,16],[4,8,16],[13,14,15,16]]
theorem w1047 : Wins g1047 := branching (S:=[g508,g680,g1046]) (c:=[0,0,7,0,272,0,272,2,272,0,0,0,0,272,272,272,518]) (by decide +kernel) (push w508 (push w680 (push w1046 emptyBook)))
def g1048 : Family := [[4,7,10],[6,16],[14,15,16]]
theorem w1048 : Wins g1048 := branching (S:=[g501,g78,g93,g398,g342]) (c:=[0,0,0,0,16,0,272,528,0,0,784,0,0,0,272,272,1030]) (by decide +kernel) (push w501 (push w78 (push w93 (push w398 (push w342 emptyBook)))))
def g1049 : Family := [[4,7,10,13],[6,16],[13,15,16]]
theorem w1049 : Wins g1049 := branching (S:=[g500,g109,g92,g503,g78,g85]) (c:=[0,0,0,0,16,0,272,528,0,0,784,0,0,1040,0,272,1286]) (by decide +kernel) (push w500 (push w109 (push w92 (push w503 (push w78 (push w85 emptyBook))))))
def g1050 : Family := [[4,7,10,13],[6,16],[13,14,16]]
theorem w1050 : Wins g1050 := branching (S:=[g500,g109,g92,g503,g78,g86]) (c:=[0,0,0,0,16,0,272,528,0,0,784,0,0,1040,272,0,1286]) (by decide +kernel) (push w500 (push w109 (push w92 (push w503 (push w78 (push w86 emptyBook))))))
def g1051 : Family := [[2,7,12],[10,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w1051 : Wins g1051 := branching (S:=[g79,g206,g39,g60,g1046,g342,g85,g86]) (c:=[0,0,12,0,268,0,0,524,12,0,780,0,1034,1292,1548,1804,0]) (by decide +kernel) (push w79 (push w206 (push w39 (push w60 (push w1046 (push w342 (push w85 (push w86 emptyBook))))))))
def g1052 : Family := [[2,7,12],[10,12],[4,7,10,13],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w1052 : Wins g1052 := branching (S:=[g507,g518,g1025,g488,g522,g1047,g1048,g1049,g1050,g1051]) (c:=[0,0,12,0,268,0,528,780,12,0,1036,0,1290,1548,1804,2060,2310]) (by decide +kernel) (push w507 (push w518 (push w1025 (push w488 (push w522 (push w1047 (push w1048 (push w1049 (push w1050 (push w1051 emptyBook))))))))))
def g1053 : Family := [[6,16],[4,8,16],[14,15,16]]
theorem w1053 : Wins g1053 := branching (S:=[[],g413]) (c:=[0,0,0,0,16,0,16,0,16,0,0,0,0,0,16,16,262]) (by decide +kernel) (push noGoals (push w413 emptyBook))
def g1054 : Family := [[10,11],[6,11,16],[4,8,16],[14,15,16]]
theorem w1054 : Wins g1054 := branching (S:=[g452,g62,g1053,g413]) (c:=[0,0,0,0,16,0,16,0,16,0,267,522,0,0,16,16,779]) (by decide +kernel) (push w452 (push w62 (push w1053 (push w413 emptyBook))))
def g1055 : Family := [[2,7],[14,15]]
theorem w1055 : Wins g1055 := branching (S:=[g10,g680]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w680 emptyBook))
def g1056 : Family := [[2,7],[13,15]]
theorem w1056 : Wins g1056 := branching (S:=[g12,g680]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w680 emptyBook))
def g1057 : Family := [[2,7],[13,14]]
theorem w1057 : Wins g1057 := branching (S:=[g14,g680]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w680 emptyBook))
def g1058 : Family := [[2,7],[4,7,10,13],[4,8],[13,14,15]]
theorem w1058 : Wins g1058 := branching (S:=[g65,g703,g1035,g681,g1055,g1056,g1057]) (c:=[0,0,7,0,264,0,0,514,772,0,772,0,0,1028,1284,1540,0]) (by decide +kernel) (push w65 (push w703 (push w1035 (push w681 (push w1055 (push w1056 (push w1057 emptyBook)))))))
def g1059 : Family := [[2,7],[10,11],[4,7,10,13],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w1059 : Wins g1059 := branching (S:=[g509,g683,g1026,g1036,g1039,g1041,g1047,g1054,g1058]) (c:=[0,0,7,0,266,0,523,770,1040,0,1291,1546,0,1799,1040,1040,2059]) (by decide +kernel) (push w509 (push w683 (push w1026 (push w1036 (push w1039 (push w1041 (push w1047 (push w1054 (push w1058 emptyBook)))))))))
def g1060 : Family := [[2,7,12],[10,11,12],[4,7,10],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w1060 : Wins g1060 := branching (S:=[g510,g676,g1027,g490,g1042,g1048,g1054,g550]) (c:=[0,0,12,0,268,0,528,780,12,0,1036,1292,1543,0,528,528,1804]) (by decide +kernel) (push w510 (push w676 (push w1027 (push w490 (push w1042 (push w1048 (push w1054 (push w550 emptyBook))))))))
def g1061 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w1061 : Wins g1061 := branching (S:=[g511,g677,g1023,g491,g1043,g1049,g1039,g1027,g551]) (c:=[0,0,12,0,268,0,528,780,12,0,1036,1292,1552,1808,0,528,2060]) (by decide +kernel) (push w511 (push w677 (push w1023 (push w491 (push w1043 (push w1049 (push w1039 (push w1027 (push w551 emptyBook)))))))))
def g1062 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w1062 : Wins g1062 := branching (S:=[g512,g678,g1023,g492,g1044,g1050,g1039,g1027,g552]) (c:=[0,0,12,0,268,0,528,780,12,0,1036,1292,1552,1808,528,0,2060]) (by decide +kernel) (push w512 (push w678 (push w1023 (push w492 (push w1044 (push w1050 (push w1039 (push w1027 (push w552 emptyBook)))))))))
def g1063 : Family := [[3,7,11]]
theorem w1063 : Wins g1063 := branching (S:=[[]]) (c:=[0,0,0,7,0,0,0,3,0,0,0,3,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1064 : Family := [[3,7,11,15],[13,14,15]]
theorem w1064 : Wins g1064 := branching (S:=[[],g1063]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,15,15,269,0]) (by decide +kernel) (push noGoals (push w1063 emptyBook))
def g1065 : Family := [[3,7,11,15],[14,15]]
theorem w1065 : Wins g1065 := branching (S:=[[],g1063]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,0,15,270,0]) (by decide +kernel) (push noGoals (push w1063 emptyBook))
def g1066 : Family := [[3,4],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w1066 : Wins g1066 := branching (S:=[g972,g206,g39,g1064,g79,g1065,g85,g86]) (c:=[0,0,0,4,259,0,0,515,0,0,772,1027,0,1284,1539,1795,0]) (by decide +kernel) (push w972 (push w206 (push w39 (push w1064 (push w79 (push w1065 (push w85 (push w86 emptyBook))))))))
def g1067 : Family := [[2,3],[3,7,11,15]]
theorem w1067 : Wins g1067 := branching (S:=[[],g970]) (c:=[0,0,3,258,0,0,0,3,0,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals (push w970 emptyBook))
def g1068 : Family := [[2,3],[7,10,13],[3,7,11,15],[13,14,15]]
theorem w1068 : Wins g1068 := branching (S:=[g206,g977,g568,g1067,g543,g715]) (c:=[0,0,3,258,0,0,0,515,0,0,781,3,0,1027,781,1283,0]) (by decide +kernel) (push w206 (push w977 (push w568 (push w1067 (push w543 (push w715 emptyBook))))))
def g1069 : Family := [[2,3,4],[3,11,15]]
theorem w1069 : Wins g1069 := branching (S:=[[],g91]) (c:=[0,0,3,258,3,0,0,0,0,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals (push w91 emptyBook))
def g1070 : Family := [[2,3,4],[4,10,13],[3,11,15],[13,14,15]]
theorem w1070 : Wins g1070 := branching (S:=[g39,g601,g568,g749,g759,g1069,g840]) (c:=[0,0,3,260,515,0,0,0,0,0,772,3,0,1028,1293,1539,0]) (by decide +kernel) (push w39 (push w601 (push w568 (push w749 (push w759 (push w1069 (push w840 emptyBook)))))))
def g1071 : Family := [[2,3,4],[4,7,10]]
theorem w1071 : Wins g1071 := branching (S:=[[],g501]) (c:=[0,0,4,4,258,0,0,4,0,0,4,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w501 emptyBook))
def g1072 : Family := [[2,3,4],[3,7,11,15]]
theorem w1072 : Wins g1072 := branching (S:=[[],g970]) (c:=[0,0,3,258,3,0,0,3,0,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals (push w970 emptyBook))
def g1073 : Family := [[2,3,4],[3,7,11]]
theorem w1073 : Wins g1073 := branching (S:=[[],g971]) (c:=[0,0,3,258,3,0,0,3,0,0,0,3,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w971 emptyBook))
def g1074 : Family := [[2,3,4],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w1074 : Wins g1074 := branching (S:=[g79,g972,g206,g39,g1064,g1071,g1072,g1073]) (c:=[0,0,3,260,515,0,0,771,0,0,1028,3,0,1295,1549,1805,0]) (by decide +kernel) (push w79 (push w972 (push w206 (push w39 (push w1064 (push w1071 (push w1072 (push w1073 emptyBook))))))))
def g1075 : Family := [[2,3,4],[4,7,13],[3,7,11,15],[13,14,15]]
theorem w1075 : Wins g1075 := branching (S:=[g1064,g972,g1067,g749,g60,g1065,g1072,g1073]) (c:=[0,0,4,260,525,0,0,772,0,0,0,1027,0,1284,1549,1805,0]) (by decide +kernel) (push w1064 (push w972 (push w1067 (push w749 (push w60 (push w1065 (push w1072 (push w1073 emptyBook))))))))
def g1076 : Family := [[2,4],[4,7,10,13]]
theorem w1076 : Wins g1076 := branching (S:=[[],g500]) (c:=[0,0,4,0,258,0,0,4,0,0,4,0,0,4,0,0,0]) (by decide +kernel) (push noGoals (push w500 emptyBook))
def g1077 : Family := [[2,3,4],[4,7,10,13]]
theorem w1077 : Wins g1077 := branching (S:=[[],g500]) (c:=[0,0,4,4,258,0,0,4,0,0,4,0,0,4,0,0,0]) (by decide +kernel) (push noGoals (push w500 emptyBook))
def g1078 : Family := [[2,3,4],[4,7,10,13],[3,7,15],[13,14,15]]
theorem w1078 : Wins g1078 := branching (S:=[g79,g1076,g206,g39,g60,g1071,g1077,g86]) (c:=[0,0,3,271,515,0,0,771,0,0,1027,0,0,1295,1551,1795,0]) (by decide +kernel) (push w79 (push w1076 (push w206 (push w39 (push w60 (push w1071 (push w1077 (push w86 emptyBook))))))))
def g1079 : Family := [[10,11],[3,11,15],[13,14,15]]
theorem w1079 : Wins g1079 := branching (S:=[g0,g887,g10,g12,g14]) (c:=[0,0,0,11,0,0,0,0,0,0,11,266,0,523,779,1035,0]) (by decide +kernel) (push w0 (push w887 (push w10 (push w12 (push w14 emptyBook)))))
def g1080 : Family := [[2,7],[3,7,15],[13,14,15]]
theorem w1080 : Wins g1080 := branching (S:=[g0,g887,g10,g12,g14]) (c:=[0,0,7,7,0,0,0,258,0,0,0,0,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w887 (push w10 (push w12 (push w14 emptyBook)))))
def g1081 : Family := [[10,11],[14,15]]
theorem w1081 : Wins g1081 := branching (S:=[g10,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,0,271,270,0]) (by decide +kernel) (push w10 (push w452 emptyBook))
def g1082 : Family := [[10,11],[13,15]]
theorem w1082 : Wins g1082 := branching (S:=[g12,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,271,0,269,0]) (by decide +kernel) (push w12 (push w452 emptyBook))
def g1083 : Family := [[10,11],[13,14]]
theorem w1083 : Wins g1083 := branching (S:=[g14,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,270,269,0,0]) (by decide +kernel) (push w14 (push w452 emptyBook))
def g1084 : Family := [[2,7],[10,11],[3,7,11,15],[13,14,15]]
theorem w1084 : Wins g1084 := branching (S:=[g419,g1079,g681,g1080,g1081,g1082,g1083]) (c:=[0,0,7,7,0,0,0,258,0,0,523,778,0,1031,1287,1543,0]) (by decide +kernel) (push w419 (push w1079 (push w681 (push w1080 (push w1081 (push w1082 (push w1083 emptyBook)))))))
def g1085 : Family := [[3,7]]
theorem w1085 : Wins g1085 := branching (S:=[[]]) (c:=[0,0,0,7,0,0,0,3,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1086 : Family := [[3,7,15],[14,15]]
theorem w1086 : Wins g1086 := branching (S:=[[],g1085]) (c:=[0,0,0,15,0,0,0,15,0,0,0,0,0,0,15,270,0]) (by decide +kernel) (push noGoals (push w1085 emptyBook))
def g1087 : Family := [[2,7,12],[10,11,12],[3,7,11]]
theorem w1087 : Wins g1087 := branching (S:=[g143,g137,g191,g451,g452]) (c:=[0,0,7,7,0,0,0,267,0,0,523,775,1031,0,0,0,0]) (by decide +kernel) (push w143 (push w137 (push w191 (push w451 (push w452 emptyBook)))))
def g1088 : Family := [[2,7,12],[10,11,12],[3,7,11,15],[14,15]]
theorem w1088 : Wins g1088 := branching (S:=[g1065,g1011,g759,g1086,g1081,g1087]) (c:=[0,0,12,271,0,0,0,524,0,0,12,780,1031,0,271,1294,0]) (by decide +kernel) (push w1065 (push w1011 (push w759 (push w1086 (push w1081 (push w1087 emptyBook))))))
def g1089 : Family := [[2,3,4],[4,7,10,13],[3,7,11,15],[13,15]]
theorem w1089 : Wins g1089 := branching (S:=[g85,g1076,g1067,g1069,g1072,g1077,g1071,g1073]) (c:=[0,0,3,271,525,0,0,781,0,0,1037,1295,0,1551,0,1805,0]) (by decide +kernel) (push w85 (push w1076 (push w1067 (push w1069 (push w1072 (push w1077 (push w1071 (push w1073 emptyBook))))))))
def g1090 : Family := [[7,11],[13,14]]
theorem w1090 : Wins g1090 := branching (S:=[g14,g971]) (c:=[0,0,0,0,0,0,0,11,0,0,0,7,0,270,269,0,0]) (by decide +kernel) (push w14 (push w971 emptyBook))
def g1091 : Family := [[2,3,4],[4,7,10],[3,7,11]]
theorem w1091 : Wins g1091 := branching (S:=[g78,g971,g501,g93,g1063]) (c:=[0,0,3,260,515,0,0,771,0,0,1028,3,0,0,0,0,0]) (by decide +kernel) (push w78 (push w971 (push w501 (push w93 (push w1063 emptyBook)))))
def g1092 : Family := [[2,3,4],[4,7,10,13],[3,7,11],[13,14]]
theorem w1092 : Wins g1092 := branching (S:=[g86,g1090,g715,g840,g1073,g1091]) (c:=[0,0,3,260,515,0,0,771,0,0,1037,3,0,1294,1037,0,0]) (by decide +kernel) (push w86 (push w1090 (push w715 (push w840 (push w1073 (push w1091 emptyBook))))))
def g1093 : Family := [[2,3,4],[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12],[13,14,15]]
theorem w1093 : Wins g1093 := branching (S:=[g1066,g1021,g1068,g1070,g1074,g1075,g1078,g1084,g1088,g1089,g1092]) (c:=[0,0,12,260,524,0,0,780,1036,0,1292,1548,1796,2052,2316,2572,0]) (by decide +kernel) (push w1066 (push w1021 (push w1068 (push w1070 (push w1074 (push w1075 (push w1078 (push w1084 (push w1088 (push w1089 (push w1092 emptyBook)))))))))))
def g1094 : Family := [[2,3,4],[3,6],[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w1094 : Wins g1094 := branching (S:=[g514,g1022,g684,g1031,g1037,g1040,g1045,g1052,g1059,g1060,g1061,g1062,g1093]) (c:=[0,0,3,262,515,0,771,1027,1283,0,1539,1795,2051,2307,2563,2819,3078]) (by decide +kernel) (push w514 (push w1022 (push w684 (push w1031 (push w1037 (push w1040 (push w1045 (push w1052 (push w1059 (push w1060 (push w1061 (push w1062 (push w1093 emptyBook)))))))))))))
def g1095 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,13],[3,7,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w1095 : Wins g1095 := branching (S:=[g727,g581,g729,g769,g732,g885,g768,g770,g771,g772,g773,g774,g775]) (c:=[0,0,7,263,519,775,1031,1284,1543,0,0,1799,2055,2311,2567,2823,3079]) (by decide +kernel) (push w727 (push w581 (push w729 (push w769 (push w732 (push w885 (push w768 (push w770 (push w771 (push w772 (push w773 (push w774 (push w775 emptyBook)))))))))))))
def g1096 : Family := [[3,4],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w1096 : Wins g1096 := branching (S:=[g515,g571,g726,g777]) (c:=[0,0,0,4,259,0,528,0,528,0,0,0,528,528,528,528,774]) (by decide +kernel) (push w515 (push w571 (push w726 (push w777 emptyBook))))
def g1097 : Family := [[2,3],[6,16],[8,12,16],[13,14,15,16]]
theorem w1097 : Wins g1097 := branching (S:=[g571,g728,g780]) (c:=[0,0,3,2,0,0,272,0,272,0,0,0,272,272,272,272,518]) (by decide +kernel) (push w571 (push w728 (push w780 emptyBook)))
def g1098 : Family := [[2,3,4],[6,16],[4,8,16],[13,14,15,16]]
theorem w1098 : Wins g1098 := branching (S:=[g726,g580,g728,g730,g806]) (c:=[0,0,16,272,528,0,784,0,784,0,0,0,0,784,784,784,1030]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w806 emptyBook)))))
def g1099 : Family := [[2,3,4],[6,16],[4,8,12,16],[14,15,16]]
theorem w1099 : Wins g1099 := branching (S:=[g726,g580,g728,g730,g809]) (c:=[0,0,16,272,528,0,784,0,784,0,0,0,784,0,784,784,1030]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w809 emptyBook)))))
def g1100 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10,13],[3,7,15]]
theorem w1100 : Wins g1100 := branching (S:=[g726,g580,g728,g730,g896]) (c:=[0,0,7,263,519,775,775,1026,775,0,775,0,775,775,0,775,0]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w896 emptyBook)))))
def g1101 : Family := [[2,3,4],[6,16],[4,8,12,16],[13,14,16]]
theorem w1101 : Wins g1101 := branching (S:=[g726,g580,g728,g730,g812]) (c:=[0,0,16,272,528,0,784,0,784,0,0,0,784,784,784,0,1030]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w812 emptyBook)))))
def g1102 : Family := [[7,12],[3,7,15],[13,14,15]]
theorem w1102 : Wins g1102 := branching (S:=[g0,g887,g10,g12,g14]) (c:=[0,0,0,7,0,0,0,268,0,0,0,0,7,519,775,1031,0]) (by decide +kernel) (push w0 (push w887 (push w10 (push w12 (push w14 emptyBook)))))
def g1103 : Family := [[2,7,12],[3,7]]
theorem w1103 : Wins g1103 := branching (S:=[[],g137]) (c:=[0,0,7,7,0,0,0,259,0,0,0,0,7,0,0,0,0]) (by decide +kernel) (push noGoals (push w137 emptyBook))
def g1104 : Family := [[2,7,12],[3,7,15],[14,15]]
theorem w1104 : Wins g1104 := branching (S:=[g10,g191,g137,g1103]) (c:=[0,0,7,271,0,0,0,527,0,0,0,0,7,0,271,782,0]) (by decide +kernel) (push w10 (push w191 (push w137 (push w1103 emptyBook))))
def g1105 : Family := [[7,12]]
theorem w1105 : Wins g1105 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,12,0,0,0,0,7,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1106 : Family := [[7,10,13],[8,12]]
theorem w1106 : Wins g1106 := branching (S:=[g117,g500,g457]) (c:=[0,0,0,0,0,0,0,8,268,0,519,0,264,519,0,0,0]) (by decide +kernel) (push w117 (push w500 (push w457 emptyBook)))
def g1107 : Family := [[2,3,4],[2,7,12],[4,7,10,13],[4,8,12]]
theorem w1107 : Wins g1107 := branching (S:=[g1105,g191,g1106,g137,g680]) (c:=[0,0,4,260,514,0,0,772,260,0,260,0,1028,260,0,0,0]) (by decide +kernel) (push w1105 (push w191 (push w1106 (push w137 (push w680 emptyBook)))))
def g1108 : Family := [[2,3,4],[2,7,12],[4,7,10,13],[3,7,15],[4,8,12],[13,14,15]]
theorem w1108 : Wins g1108 := branching (S:=[g1102,g635,g780,g943,g958,g1080,g1104,g1107,g812]) (c:=[0,0,4,260,519,0,0,772,1028,0,1028,0,1284,1540,1807,2055,0]) (by decide +kernel) (push w1102 (push w635 (push w780 (push w943 (push w958 (push w1080 (push w1104 (push w1107 (push w812 emptyBook)))))))))
def g1109 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10,13],[3,7,15],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w1109 : Wins g1109 := branching (S:=[g1096,g623,g1097,g770,g805,g904,g952,g1098,g1099,g1100,g1101,g1108]) (c:=[0,0,7,263,519,775,1040,1282,1543,0,775,0,1799,2055,2320,2567,2822]) (by decide +kernel) (push w1096 (push w623 (push w1097 (push w770 (push w805 (push w904 (push w952 (push w1098 (push w1099 (push w1100 (push w1101 (push w1108 emptyBook))))))))))))
def g1110 : Family := [[3,4],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w1110 : Wins g1110 := branching (S:=[g555,g624,g726,g456]) (c:=[0,0,0,4,259,0,528,0,4,0,0,528,0,528,528,528,772]) (by decide +kernel) (push w555 (push w624 (push w726 (push w456 emptyBook))))
def g1111 : Family := [[2,3],[6,11,16],[8,16],[13,14,15,16]]
theorem w1111 : Wins g1111 := branching (S:=[g624,g728,g950]) (c:=[0,0,3,2,0,0,272,0,272,0,0,272,0,272,272,272,520]) (by decide +kernel) (push w624 (push w728 (push w950 emptyBook)))
def g1112 : Family := [[2,3,4],[6,11,16],[4,8,16],[14,15,16]]
theorem w1112 : Wins g1112 := branching (S:=[g726,g580,g728,g730,g489]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,0,0,784,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w489 emptyBook)))))
def g1113 : Family := [[2,3,4],[6,11,16],[4,8,16],[13,15,16]]
theorem w1113 : Wins g1113 := branching (S:=[g726,g580,g728,g730,g496]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,0,784,0,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w496 emptyBook)))))
def g1114 : Family := [[2,3,4],[6,11,16],[4,8,16],[13,14,16]]
theorem w1114 : Wins g1114 := branching (S:=[g726,g580,g728,g730,g497]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,0,784,784,0,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w497 emptyBook)))))
def g1115 : Family := [[2,3,4],[6,11],[4,8],[13,14,15]]
theorem w1115 : Wins g1115 := branching (S:=[g456,g950,g806,g489,g496,g497]) (c:=[0,0,4,4,264,0,523,0,4,0,0,518,0,772,1028,1284,0]) (by decide +kernel) (push w456 (push w950 (push w806 (push w489 (push w496 (push w497 emptyBook))))))
def g1116 : Family := [[2,3,4],[5,6,7,8],[2,7],[4,7,10,13],[3,7,11,15],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w1116 : Wins g1116 := branching (S:=[g1110,g625,g1111,g771,g807,g911,g953,g1098,g1112,g1113,g1114,g1115]) (c:=[0,0,7,263,519,775,1031,1282,1543,0,775,1799,0,2055,2311,2567,2823]) (by decide +kernel) (push w1110 (push w625 (push w1111 (push w771 (push w807 (push w911 (push w953 (push w1098 (push w1112 (push w1113 (push w1114 (push w1115 emptyBook))))))))))))
def g1117 : Family := [[3,4],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w1117 : Wins g1117 := branching (S:=[g483,g574,g726,g489]) (c:=[0,0,0,4,259,0,528,0,528,0,0,528,528,0,528,528,772]) (by decide +kernel) (push w483 (push w574 (push w726 (push w489 emptyBook))))
def g1118 : Family := [[2,3],[6,11,16],[8,12,16],[14,15,16]]
theorem w1118 : Wins g1118 := branching (S:=[g574,g728,g708]) (c:=[0,0,3,2,0,0,272,0,272,0,0,272,272,0,272,272,514]) (by decide +kernel) (push w574 (push w728 (push w708 emptyBook)))
def g1119 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10],[3,7,11,15]]
theorem w1119 : Wins g1119 := branching (S:=[g726,g580,g728,g730,g906]) (c:=[0,0,7,263,519,775,775,1026,775,0,775,775,775,0,0,775,0]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w906 emptyBook)))))
def g1120 : Family := [[2,3,4],[6,11],[4,8,12]]
theorem w1120 : Wins g1120 := branching (S:=[g484,g707,g808]) (c:=[0,0,4,4,258,0,523,0,4,0,0,518,4,0,0,0,0]) (by decide +kernel) (push w484 (push w707 (push w808 emptyBook)))
def g1121 : Family := [[2,3,4],[6,11,16],[4,8,12,16],[14,16]]
theorem w1121 : Wins g1121 := branching (S:=[g726,g580,g728,g730,g1120]) (c:=[0,0,16,272,528,0,784,0,784,0,0,784,784,0,784,0,1038]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w1120 emptyBook)))))
def g1122 : Family := [[2,3,4],[6,11],[4,8,12],[14,15]]
theorem w1122 : Wins g1122 := branching (S:=[g489,g708,g809,g1120]) (c:=[0,0,4,4,258,0,523,0,4,0,0,518,4,0,783,782,0]) (by decide +kernel) (push w489 (push w708 (push w809 (push w1120 emptyBook))))
def g1123 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10],[3,7,11,15],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w1123 : Wins g1123 := branching (S:=[g1117,g626,g1118,g772,g810,g924,g954,g1099,g1112,g1119,g1121,g1122]) (c:=[0,0,7,263,519,775,1031,1284,1543,0,775,1799,2055,0,2320,2567,2823]) (by decide +kernel) (push w1117 (push w626 (push w1118 (push w772 (push w810 (push w924 (push w954 (push w1099 (push w1112 (push w1119 (push w1121 (push w1122 emptyBook))))))))))))
def g1124 : Family := [[3,4],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w1124 : Wins g1124 := branching (S:=[g559,g627,g726,g496]) (c:=[0,0,0,4,259,0,528,0,528,0,0,528,528,528,0,528,772]) (by decide +kernel) (push w559 (push w627 (push w726 (push w496 emptyBook))))
def g1125 : Family := [[6,11],[8,12],[13,15]]
theorem w1125 : Wins g1125 := branching (S:=[g459,g496,g707]) (c:=[0,0,0,0,0,0,11,0,268,0,0,6,264,527,0,525,0]) (by decide +kernel) (push w459 (push w496 (push w707 emptyBook)))
def g1126 : Family := [[2,3],[6,11,16],[8,12,16],[13,15,16]]
theorem w1126 : Wins g1126 := branching (S:=[g627,g728,g1125]) (c:=[0,0,3,2,0,0,272,0,272,0,0,272,272,272,0,272,514]) (by decide +kernel) (push w627 (push w728 (push w1125 emptyBook)))
def g1127 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10,13],[3,7,11]]
theorem w1127 : Wins g1127 := branching (S:=[g726,g580,g728,g730,g908]) (c:=[0,0,7,263,519,775,775,1026,775,0,775,775,775,775,0,0,0]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w908 emptyBook)))))
def g1128 : Family := [[2,3,4],[4,8,12],[13,15]]
theorem w1128 : Wins g1128 := branching (S:=[g12,g459,g808]) (c:=[0,0,4,4,258,0,0,0,4,0,0,0,4,527,0,525,0]) (by decide +kernel) (push w12 (push w459 (push w808 emptyBook)))
def g1129 : Family := [[2,3,4],[6,11],[4,8,12],[13,15]]
theorem w1129 : Wins g1129 := branching (S:=[g496,g1125,g1128,g1120]) (c:=[0,0,4,4,258,0,523,0,4,0,0,518,4,783,0,781,0]) (by decide +kernel) (push w496 (push w1125 (push w1128 (push w1120 emptyBook))))
def g1130 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10,13],[3,7,11,15],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w1130 : Wins g1130 := branching (S:=[g1124,g628,g1126,g773,g811,g931,g955,g1100,g1113,g1119,g1127,g1129]) (c:=[0,0,7,263,519,775,1040,1282,1543,0,775,1808,2055,2320,0,2576,2823]) (by decide +kernel) (push w1124 (push w628 (push w1126 (push w773 (push w811 (push w931 (push w955 (push w1100 (push w1113 (push w1119 (push w1127 (push w1129 emptyBook))))))))))))
def g1131 : Family := [[3,4],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w1131 : Wins g1131 := branching (S:=[g560,g575,g726,g497]) (c:=[0,0,0,4,259,0,528,0,528,0,0,528,528,528,528,0,772]) (by decide +kernel) (push w560 (push w575 (push w726 (push w497 emptyBook))))
def g1132 : Family := [[6,11],[8,12],[13,14]]
theorem w1132 : Wins g1132 := branching (S:=[g460,g497,g707]) (c:=[0,0,0,0,0,0,11,0,268,0,0,6,264,526,525,0,0]) (by decide +kernel) (push w460 (push w497 (push w707 emptyBook)))
def g1133 : Family := [[2,3],[6,11,16],[8,12,16],[13,14,16]]
theorem w1133 : Wins g1133 := branching (S:=[g575,g728,g1132]) (c:=[0,0,3,2,0,0,272,0,272,0,0,272,272,272,272,0,514]) (by decide +kernel) (push w575 (push w728 (push w1132 emptyBook)))
def g1134 : Family := [[2,3,4],[6,11],[4,8,12],[13,14]]
theorem w1134 : Wins g1134 := branching (S:=[g497,g1132,g812,g1120]) (c:=[0,0,4,4,258,0,523,0,4,0,0,518,4,782,781,0,0]) (by decide +kernel) (push w497 (push w1132 (push w812 (push w1120 emptyBook))))
def g1135 : Family := [[2,3,4],[5,6,7,8],[2,7,12],[4,7,10,13],[3,7,11],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w1135 : Wins g1135 := branching (S:=[g1131,g629,g1133,g774,g813,g941,g956,g1101,g1114,g1121,g1127,g1134]) (c:=[0,0,7,263,519,775,1031,1282,1543,0,775,1799,2055,2311,2576,0,2823]) (by decide +kernel) (push w1131 (push w629 (push w1133 (push w774 (push w813 (push w941 (push w956 (push w1101 (push w1114 (push w1121 (push w1127 (push w1134 emptyBook))))))))))))
def g1136 : Family := [[5,9],[9,10,11,12],[13,14,15]]
theorem w1136 : Wins g1136 := branching (S:=[g0,g147,g10,g12,g14]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,9,521,777,1033,0]) (by decide +kernel) (push w0 (push w147 (push w10 (push w12 (push w14 emptyBook)))))
def g1137 : Family := [[7,12],[3,7,11,15],[13,14,15]]
theorem w1137 : Wins g1137 := branching (S:=[g0,g749,g10,g12,g14]) (c:=[0,0,0,7,0,0,0,268,0,0,0,7,7,519,775,1031,0]) (by decide +kernel) (push w0 (push w749 (push w10 (push w12 (push w14 emptyBook)))))
def g1138 : Family := [[5,9],[13,14]]
theorem w1138 : Wins g1138 := branching (S:=[g14,g528]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w528 emptyBook))
def g1139 : Family := [[5,9],[3,11,15],[13,14,15]]
theorem w1139 : Wins g1139 := branching (S:=[g528,g749,g1138]) (c:=[0,0,0,15,0,265,0,0,0,261,0,15,0,15,15,515,0]) (by decide +kernel) (push w528 (push w749 (push w1138 emptyBook)))
def g1140 : Family := [[3,7,15],[13,14,15]]
theorem w1140 : Wins g1140 := branching (S:=[[],g14]) (c:=[0,0,0,15,0,0,0,15,0,0,0,0,0,15,15,259,0]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g1141 : Family := [[3,7,11,15],[13,15]]
theorem w1141 : Wins g1141 := branching (S:=[[],g1063]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,15,0,269,0]) (by decide +kernel) (push noGoals (push w1063 emptyBook))
def g1142 : Family := [[7,12],[10,11,12],[3,7,11,15],[13,14,15]]
theorem w1142 : Wins g1142 := branching (S:=[g147,g749,g1064,g1140,g419,g1065,g1141,g1019]) (c:=[0,0,0,7,0,0,0,268,0,0,524,780,1031,1292,1548,1799,0]) (by decide +kernel) (push w147 (push w749 (push w1064 (push w1140 (push w419 (push w1065 (push w1141 (push w1019 emptyBook))))))))
def g1143 : Family := [[5,9],[9,10,12],[13,14,15]]
theorem w1143 : Wins g1143 := branching (S:=[g0,g999,g10,g12,g14]) (c:=[0,0,0,0,0,9,0,0,0,261,9,0,9,521,777,1033,0]) (by decide +kernel) (push w0 (push w999 (push w10 (push w12 (push w14 emptyBook)))))
def g1144 : Family := [[5,9],[9,10,11],[13,14,15]]
theorem w1144 : Wins g1144 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g1145 : Family := [[10,11,12],[14,15]]
theorem w1145 : Wins g1145 := branching (S:=[g10,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,0,271,270,0]) (by decide +kernel) (push w10 (push w143 emptyBook))
def g1146 : Family := [[5,9],[9,10,11,12],[14,15]]
theorem w1146 : Wins g1146 := branching (S:=[g10,g1145,g450]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,9,0,527,526,0]) (by decide +kernel) (push w10 (push w1145 (push w450 emptyBook)))
def g1147 : Family := [[10,11,12],[13,15]]
theorem w1147 : Wins g1147 := branching (S:=[g12,g143]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,10,271,0,269,0]) (by decide +kernel) (push w12 (push w143 emptyBook))
def g1148 : Family := [[5,9],[9,10,11,12],[13,15]]
theorem w1148 : Wins g1148 := branching (S:=[g12,g1147,g450]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,9,527,0,525,0]) (by decide +kernel) (push w12 (push w1147 (push w450 emptyBook)))
def g1149 : Family := [[5,9],[9,10,11,12],[13,14]]
theorem w1149 : Wins g1149 := branching (S:=[g14,g1019,g450]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,9,526,525,0,0]) (by decide +kernel) (push w14 (push w1019 (push w450 emptyBook)))
def g1150 : Family := [[5,9],[7,12],[9,10,11,12],[3,7,11,15],[13,14,15]]
theorem w1150 : Wins g1150 := branching (S:=[g1136,g1137,g1139,g1142,g1143,g1144,g1146,g1148,g1149]) (c:=[0,0,0,7,0,265,0,524,0,773,265,1031,1287,1543,1799,2055,0]) (by decide +kernel) (push w1136 (push w1137 (push w1139 (push w1142 (push w1143 (push w1144 (push w1146 (push w1148 (push w1149 emptyBook)))))))))
def g1151 : Family := [[2,7,12],[7,11,15],[13,14,15]]
theorem w1151 : Wins g1151 := branching (S:=[g0,g137,g191,g14]) (c:=[0,0,7,0,0,0,0,271,0,0,0,7,7,527,527,775,0]) (by decide +kernel) (push w0 (push w137 (push w191 (push w14 emptyBook))))
def g1152 : Family := [[2,12],[10,11,12]]
theorem w1152 : Wins g1152 := branching (S:=[[],g452]) (c:=[0,0,12,0,0,0,0,0,0,0,12,12,258,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g1153 : Family := [[5,9],[2,12],[9,10,11,12]]
theorem w1153 : Wins g1153 := branching (S:=[g528,g137,g1152,g455]) (c:=[0,0,12,0,0,265,0,0,0,517,265,265,770,0,0,0,0]) (by decide +kernel) (push w528 (push w137 (push w1152 (push w455 emptyBook))))
def g1154 : Family := [[5,9],[2,7,12],[9,10,11,12]]
theorem w1154 : Wins g1154 := branching (S:=[g1105,g191,g137,g1011,g680]) (c:=[0,0,9,0,0,265,0,521,0,773,265,265,1033,0,0,0,0]) (by decide +kernel) (push w1105 (push w191 (push w137 (push w1011 (push w680 emptyBook)))))
def g1155 : Family := [[5,9],[2,7,12],[9,10,11,12],[7,11,15],[13,14,15]]
theorem w1155 : Wins g1155 := branching (S:=[g1136,g1151,g1153,g1021,g1143,g1144,g1154,g1149]) (c:=[0,0,7,0,0,265,0,527,0,773,265,1031,1287,1551,1551,1799,0]) (by decide +kernel) (push w1136 (push w1151 (push w1153 (push w1021 (push w1143 (push w1144 (push w1154 (push w1149 emptyBook))))))))
def g1156 : Family := [[5,9],[11,15]]
theorem w1156 : Wins g1156 := branching (S:=[g91,g528]) (c:=[0,0,0,0,0,9,0,0,0,5,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w528 emptyBook))
def g1157 : Family := [[5,9],[14,15]]
theorem w1157 : Wins g1157 := branching (S:=[g10,g528]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w528 emptyBook))
def g1158 : Family := [[7,15]]
theorem w1158 : Wins g1158 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,7,0]) (by decide +kernel) (push noGoals emptyBook)
def g1159 : Family := [[5,9],[7,11,15]]
theorem w1159 : Wins g1159 := branching (S:=[g970,g91,g1158,g971]) (c:=[0,0,0,0,0,9,0,261,0,5,0,517,0,0,0,773,0]) (by decide +kernel) (push w970 (push w91 (push w1158 (push w971 emptyBook))))
def g1160 : Family := [[5,9],[7,10,13],[7,11,15],[13,14,15]]
theorem w1160 : Wins g1160 := branching (S:=[g977,g1156,g478,g1157,g1159,g1138]) (c:=[0,0,0,0,0,9,0,269,0,5,519,519,0,775,1037,1287,0]) (by decide +kernel) (push w977 (push w1156 (push w478 (push w1157 (push w1159 (push w1138 emptyBook))))))
def g1161 : Family := [[5,9],[10,13],[13,14,15]]
theorem w1161 : Wins g1161 := branching (S:=[g568,g528,g1157]) (c:=[0,0,0,0,0,9,0,0,0,5,269,0,0,522,269,269,0]) (by decide +kernel) (push w568 (push w528 (push w1157 emptyBook)))
def g1162 : Family := [[2,3],[5,9],[3,7,11,15]]
theorem w1162 : Wins g1162 := branching (S:=[g528,g1159,g1067]) (c:=[0,0,3,258,0,521,0,3,0,517,0,3,0,0,0,3,0]) (by decide +kernel) (push w528 (push w1159 (push w1067 emptyBook)))
def g1163 : Family := [[5,9],[7,10]]
theorem w1163 : Wins g1163 := branching (S:=[g501,g528]) (c:=[0,0,0,0,0,9,0,266,0,5,263,0,0,0,0,0,0]) (by decide +kernel) (push w501 (push w528 emptyBook))
def g1164 : Family := [[5,9],[7,10],[14,15]]
theorem w1164 : Wins g1164 := branching (S:=[g543,g1157,g1163]) (c:=[0,0,0,0,0,9,0,266,0,5,263,0,0,0,527,526,0]) (by decide +kernel) (push w543 (push w1157 (push w1163 emptyBook)))
def g1165 : Family := [[5,9],[7,10,13],[13,14]]
theorem w1165 : Wins g1165 := branching (S:=[g715,g528,g1163]) (c:=[0,0,0,0,0,9,0,269,0,5,269,0,0,526,269,0,0]) (by decide +kernel) (push w715 (push w528 (push w1163 emptyBook)))
def g1166 : Family := [[2,3],[5,9],[7,10,13],[3,7,11,15],[13,14,15]]
theorem w1166 : Wins g1166 := branching (S:=[g721,g1160,g1068,g1161,g1162,g1164,g1165]) (c:=[0,0,3,258,0,521,0,771,0,517,1037,3,0,1283,1037,1539,0]) (by decide +kernel) (push w721 (push w1160 (push w1068 (push w1161 (push w1162 (push w1164 (push w1165 emptyBook)))))))
def g1167 : Family := [[3,7,11,15]]
theorem w1167 : Wins g1167 := branching (S:=[[]]) (c:=[0,0,0,7,0,0,0,3,0,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals emptyBook)
def g1168 : Family := [[7,10,13],[3,7,11,15],[13,14,15]]
theorem w1168 : Wins g1168 := branching (S:=[g0,g733,g1167,g10,g1063]) (c:=[0,0,0,7,0,0,0,269,0,0,525,7,0,775,525,1037,0]) (by decide +kernel) (push w0 (push w733 (push w1167 (push w10 (push w1063 emptyBook)))))
def g1169 : Family := [[3,7,15]]
theorem w1169 : Wins g1169 := branching (S:=[[]]) (c:=[0,0,0,7,0,0,0,3,0,0,0,0,0,0,0,3,0]) (by decide +kernel) (push noGoals emptyBook)
def g1170 : Family := [[3,7,11,15],[8,12]]
theorem w1170 : Wins g1170 := branching (S:=[g970,g733,g1167,g1169,g1063]) (c:=[0,0,0,8,0,0,0,264,524,0,0,776,520,0,0,1032,0]) (by decide +kernel) (push w970 (push w733 (push w1167 (push w1169 (push w1063 emptyBook)))))
def g1171 : Family := [[3,7,11],[8,12]]
theorem w1171 : Wins g1171 := branching (S:=[g457,g1063]) (c:=[0,0,0,7,0,0,0,3,268,0,0,3,264,0,0,0,0]) (by decide +kernel) (push w457 (push w1063 emptyBook))
def g1172 : Family := [[7,10,13],[3,7,11,15],[8,12],[13,14,15]]
theorem w1172 : Wins g1172 := branching (S:=[g16,g741,g1168,g1170,g458,g1171]) (c:=[0,0,0,7,0,0,0,269,524,0,781,7,520,1031,781,1293,0]) (by decide +kernel) (push w16 (push w741 (push w1168 (push w1170 (push w458 (push w1171 emptyBook))))))
def g1173 : Family := [[2,7],[3,7,11,15],[13,14,15]]
theorem w1173 : Wins g1173 := branching (S:=[g0,g749,g10,g12,g14]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w749 (push w10 (push w12 (push w14 emptyBook)))))
def g1174 : Family := [[2,7,12],[3,7,11],[13,14]]
theorem w1174 : Wins g1174 := branching (S:=[g14,g876,g959]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,7,526,525,0,0]) (by decide +kernel) (push w14 (push w876 (push w959 emptyBook)))
def g1175 : Family := [[2,3,4],[2,7,12],[4,7,10,13],[3,7,11,15],[4,8,12],[13,14,15]]
theorem w1175 : Wins g1175 := branching (S:=[g1137,g1151,g1172,g878,g957,g958,g1173,g960,g961,g1174]) (c:=[0,0,4,260,514,0,0,772,1028,0,1028,1284,1540,1796,2052,2308,0]) (by decide +kernel) (push w1137 (push w1151 (push w1172 (push w878 (push w957 (push w958 (push w1173 (push w960 (push w961 (push w1174 emptyBook))))))))))
def g1176 : Family := [[5,9],[4,10,13],[13,14,15]]
theorem w1176 : Wins g1176 := branching (S:=[g528,g39,g1157]) (c:=[0,0,0,0,13,265,0,0,0,261,13,0,0,516,13,13,0]) (by decide +kernel) (push w528 (push w39 (push w1157 emptyBook)))
def g1177 : Family := [[5,9],[11,15],[13,14,15]]
theorem w1177 : Wins g1177 := branching (S:=[g601,g528,g1138]) (c:=[0,0,0,0,0,9,0,0,0,5,0,271,0,271,271,523,0]) (by decide +kernel) (push w601 (push w528 (push w1138 emptyBook)))
def g1178 : Family := [[5,9],[3,11]]
theorem w1178 : Wins g1178 := branching (S:=[g528,g738]) (c:=[0,0,0,11,0,265,0,0,0,261,0,3,0,0,0,0,0]) (by decide +kernel) (push w528 (push w738 emptyBook))
def g1179 : Family := [[5,9],[3,11,15],[14,15]]
theorem w1179 : Wins g1179 := branching (S:=[g528,g759,g1178]) (c:=[0,0,0,15,0,265,0,0,0,261,0,15,0,0,15,526,0]) (by decide +kernel) (push w528 (push w759 (push w1178 emptyBook)))
def g1180 : Family := [[2,3,4],[5,9],[3,11,15]]
theorem w1180 : Wins g1180 := branching (S:=[g528,g1156,g1069]) (c:=[0,0,3,258,3,521,0,0,0,517,0,3,0,0,0,3,0]) (by decide +kernel) (push w528 (push w1156 (push w1069 emptyBook)))
def g1181 : Family := [[5,9],[4,10]]
theorem w1181 : Wins g1181 := branching (S:=[g528,g93]) (c:=[0,0,0,0,10,265,0,0,0,261,4,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w93 emptyBook))
def g1182 : Family := [[5,9],[4,10,13],[13,14]]
theorem w1182 : Wins g1182 := branching (S:=[g528,g840,g1181]) (c:=[0,0,0,0,13,265,0,0,0,261,13,0,0,526,13,0,0]) (by decide +kernel) (push w528 (push w840 (push w1181 emptyBook)))
def g1183 : Family := [[2,3,4],[5,9],[4,10,13],[3,11,15],[13,14,15]]
theorem w1183 : Wins g1183 := branching (S:=[g1176,g1177,g1161,g1070,g1139,g1179,g1180,g1182]) (c:=[0,0,3,260,515,777,0,0,0,773,1028,3,0,1284,1549,1795,0]) (by decide +kernel) (push w1176 (push w1177 (push w1161 (push w1070 (push w1139 (push w1179 (push w1180 (push w1182 emptyBook))))))))
def g1184 : Family := [[2,7,12],[10,11,12],[3,7,11,15],[13,14,15]]
theorem w1184 : Wins g1184 := branching (S:=[g1064,g147,g749,g1140,g419,g1011,g1019]) (c:=[0,0,12,263,0,0,0,524,0,0,12,780,1031,1295,1295,1543,0]) (by decide +kernel) (push w1064 (push w147 (push w749 (push w1140 (push w419 (push w1011 (push w1019 emptyBook)))))))
def g1185 : Family := [[5,9],[2,7,12],[9,10,11,12],[3,7,11,15],[13,14,15]]
theorem w1185 : Wins g1185 := branching (S:=[g1136,g1151,g957,g878,g1184,g958,g1173,g960,g961,g1174]) (c:=[0,0,7,265,0,521,0,777,0,1029,521,1289,1545,1801,2057,2313,0]) (by decide +kernel) (push w1136 (push w1151 (push w957 (push w878 (push w1184 (push w958 (push w1173 (push w960 (push w961 (push w1174 emptyBook))))))))))
def g1186 : Family := [[2,7,12],[13,14]]
theorem w1186 : Wins g1186 := branching (S:=[g14,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,270,269,0,0]) (by decide +kernel) (push w14 (push w191 emptyBook))
def g1187 : Family := [[2,7,12],[11,12],[3,7,11,15],[13,14,15]]
theorem w1187 : Wins g1187 := branching (S:=[g1064,g192,g749,g1140,g681,g1065,g1141,g1186]) (c:=[0,0,12,267,0,0,0,524,0,0,0,780,1035,1292,1548,1803,0]) (by decide +kernel) (push w1064 (push w192 (push w749 (push w1140 (push w681 (push w1065 (push w1141 (push w1186 emptyBook))))))))
def g1188 : Family := [[5,9],[2,7,12],[9,11,12],[3,7,11,15],[13,14,15]]
theorem w1188 : Wins g1188 := branching (S:=[g1137,g1151,g957,g878,g1187,g958,g1173,g960,g961,g1174]) (c:=[0,0,9,265,0,521,0,777,0,1029,0,1289,1545,1801,2057,2313,0]) (by decide +kernel) (push w1137 (push w1151 (push w957 (push w878 (push w1187 (push w958 (push w1173 (push w960 (push w961 (push w1174 emptyBook))))))))))
def g1189 : Family := [[5,9],[7,10,13]]
theorem w1189 : Wins g1189 := branching (S:=[g500,g117,g692,g501]) (c:=[0,0,0,0,0,9,0,261,0,5,517,0,0,773,0,0,0]) (by decide +kernel) (push w500 (push w117 (push w692 (push w501 emptyBook))))
def g1190 : Family := [[2,4],[5,9],[4,7,10,13]]
theorem w1190 : Wins g1190 := branching (S:=[g528,g1189,g1076]) (c:=[0,0,4,0,258,521,0,4,0,517,4,0,0,4,0,0,0]) (by decide +kernel) (push w528 (push w1189 (push w1076 emptyBook)))
def g1191 : Family := [[5,9],[4,7,13],[13,14,15]]
theorem w1191 : Wins g1191 := branching (S:=[g528,g60,g1157]) (c:=[0,0,0,0,13,265,0,13,0,261,0,0,0,516,13,13,0]) (by decide +kernel) (push w528 (push w60 (push w1157 emptyBook)))
def g1192 : Family := [[2,3,4],[5,9],[4,7,10]]
theorem w1192 : Wins g1192 := branching (S:=[g528,g1163,g1071]) (c:=[0,0,4,4,258,521,0,4,0,517,4,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w1163 (push w1071 emptyBook)))
def g1193 : Family := [[2,3,4],[5,9],[4,7,10,13]]
theorem w1193 : Wins g1193 := branching (S:=[g528,g1189,g1077]) (c:=[0,0,4,4,258,521,0,4,0,517,4,0,0,4,0,0,0]) (by decide +kernel) (push w528 (push w1189 (push w1077 emptyBook)))
def g1194 : Family := [[5,9],[4,7,10]]
theorem w1194 : Wins g1194 := branching (S:=[g501,g78,g528]) (c:=[0,0,0,0,5,265,0,516,0,261,516,0,0,0,0,0,0]) (by decide +kernel) (push w501 (push w78 (push w528 emptyBook)))
def g1195 : Family := [[5,9],[4,7,10,13],[13,14]]
theorem w1195 : Wins g1195 := branching (S:=[g528,g86,g1194]) (c:=[0,0,0,0,13,265,0,13,0,261,13,0,0,526,13,0,0]) (by decide +kernel) (push w528 (push w86 (push w1194 emptyBook)))
def g1196 : Family := [[2,3,4],[5,9],[4,7,10,13],[3,7,15],[13,14,15]]
theorem w1196 : Wins g1196 := branching (S:=[g529,g1190,g721,g1078,g1176,g1191,g1192,g1193,g1195]) (c:=[0,0,3,271,515,777,0,1027,0,773,1283,0,0,1551,1807,2051,0]) (by decide +kernel) (push w529 (push w1190 (push w721 (push w1078 (push w1176 (push w1191 (push w1192 (push w1193 (push w1195 emptyBook)))))))))
def g1197 : Family := [[5,9],[9,10,11],[3,11,15],[13,14,15]]
theorem w1197 : Wins g1197 := branching (S:=[g601,g749,g1079,g887,g759,g909,g876]) (c:=[0,0,0,9,0,265,0,0,0,517,265,777,0,1033,1289,1545,0]) (by decide +kernel) (push w601 (push w749 (push w1079 (push w887 (push w759 (push w909 (push w876 emptyBook)))))))
def g1198 : Family := [[2,7],[3,7,11]]
theorem w1198 : Wins g1198 := branching (S:=[[],g738]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w738 emptyBook))
def g1199 : Family := [[2,7],[3,7,11,15],[14,15]]
theorem w1199 : Wins g1199 := branching (S:=[g10,g759,g680,g1198]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,0,0,527,782,0]) (by decide +kernel) (push w10 (push w759 (push w680 (push w1198 emptyBook))))
end StripBook.Higher.Jagged.Sharp
