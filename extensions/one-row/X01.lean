import X00
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g200 : Family := [[5,6,8],[2,12],[8,12,16],[13,14,15,16]]
theorem w200 : Wins g200 := branching (S:=[g30,g190,g194,g196,g34,g197,g198,g199]) (c:=[0,0,12,0,0,264,264,0,524,0,0,0,770,1036,1292,1548,1804]) (by decide +kernel) (push w30 (push w190 (push w194 (push w196 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g201 : Family := [[7,10,13],[13,14,15,16]]
theorem w201 : Wins g201 := branching (S:=[[],g5]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,263,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g202 : Family := [[10,13],[13,14,15,16]]
theorem w202 : Wins g202 := branching (S:=[[],g5]) (c:=[0,0,0,0,0,0,0,0,0,0,13,0,0,266,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g203 : Family := [[2,6,10],[14,15,16]]
theorem w203 : Wins g203 := branching (S:=[g5,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w187 emptyBook))
def g204 : Family := [[7,10,13],[13,15,16]]
theorem w204 : Wins g204 := branching (S:=[[],g35]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,263,0,13,13]) (by decide +kernel) (push noGoals (push w35 emptyBook))
def g205 : Family := [[7,10,13],[13,14,16]]
theorem w205 : Wins g205 := branching (S:=[[],g37]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,263,13,0,13]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g206 : Family := [[7,10,13],[13,14,15]]
theorem w206 : Wins g206 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,13,0,0,13,0,0,263,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g207 : Family := [[5,6,7],[2,6,10],[7,10,13],[13,14,15,16]]
theorem w207 : Wins g207 := branching (S:=[g201,g104,g202,g52,g203,g204,g205,g206]) (c:=[0,0,6,0,0,6,263,518,0,0,774,0,0,1031,1286,1542,1798]) (by decide +kernel) (push w201 (push w104 (push w202 (push w52 (push w203 (push w204 (push w205 (push w206 emptyBook))))))))
def g208 : Family := [[5,6,7],[13,14,15,16]]
theorem w208 : Wins g208 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,261,517,773,1029]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g209 : Family := [[5,6,7,8],[14,15,16]]
theorem w209 : Wins g209 := branching (S:=[g5,g48]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w48 emptyBook))
def g210 : Family := [[5,6,7,8],[13,15,16]]
theorem w210 : Wins g210 := branching (S:=[g6,g48]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w48 emptyBook))
def g211 : Family := [[5,6,7,8],[13,14,16]]
theorem w211 : Wins g211 := branching (S:=[g7,g48]) (c:=[0,0,0,0,0,6,5,5,5,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w48 emptyBook))
def g212 : Family := [[5,6,7,8],[2,7,12],[8,12,16],[13,14,15,16]]
theorem w212 : Wins g212 := branching (S:=[g49,g1,g30,g208,g9,g209,g210,g211,g50]) (c:=[0,0,12,0,0,263,263,524,780,0,0,0,1031,1292,1548,1804,2060]) (by decide +kernel) (push w49 (push w1 (push w30 (push w208 (push w9 (push w209 (push w210 (push w211 (push w50 emptyBook)))))))))
def g213 : Family := [[2,6]]
theorem w213 : Wins g213 := branching (S:=[[]]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g214 : Family := [[2,6],[9,11]]
theorem w214 : Wins g214 := branching (S:=[g4,g213]) (c:=[0,0,6,0,0,0,2,0,0,267,0,265,0,0,0,0,0]) (by decide +kernel) (push w4 (push w213 emptyBook))
def g215 : Family := [[2,6],[14,15,16]]
theorem w215 : Wins g215 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,0,258,514,770]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g216 : Family := [[2,6],[13,15,16]]
theorem w216 : Wins g216 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,258,0,514,770]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g217 : Family := [[2,6],[13,14,16]]
theorem w217 : Wins g217 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,258,514,0,770]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g218 : Family := [[2,6],[13,14,15]]
theorem w218 : Wins g218 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,258,514,770,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g219 : Family := [[2,6],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w219 : Wins g219 := branching (S:=[g8,g184,g214,g215,g216,g217,g218]) (c:=[0,0,6,0,0,0,2,0,268,268,0,268,528,780,1036,1292,1548]) (by decide +kernel) (push w8 (push w184 (push w214 (push w215 (push w216 (push w217 (push w218 emptyBook)))))))
def g220 : Family := [[2,6,10],[9,10,11],[13,14,15]]
theorem w220 : Wins g220 := branching (S:=[g0,g54,g10,g12,g14]) (c:=[0,0,10,0,0,0,10,0,0,10,258,10,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w54 (push w10 (push w12 (push w14 emptyBook)))))
def g221 : Family := [[2,6,10],[9,10,11],[8,16],[13,14,15,16]]
theorem w221 : Wins g221 := branching (S:=[g9,g185,g214,g220]) (c:=[0,0,10,0,0,0,10,0,272,10,528,10,0,272,272,272,776]) (by decide +kernel) (push w9 (push w185 (push w214 (push w220 emptyBook))))
def g222 : Family := [[2,6,10],[14,15]]
theorem w222 : Wins g222 := branching (S:=[g10,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w187 emptyBook))
def g223 : Family := [[2,6,10],[9,10,11,12],[8,12,16],[14,15,16]]
theorem w223 : Wins g223 := branching (S:=[g11,g186,g215,g185,g222]) (c:=[0,0,10,0,0,0,10,0,272,10,524,10,784,0,272,272,1036]) (by decide +kernel) (push w11 (push w186 (push w215 (push w185 (push w222 emptyBook)))))
def g224 : Family := [[2,6,10],[13,15]]
theorem w224 : Wins g224 := branching (S:=[g12,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w187 emptyBook))
def g225 : Family := [[2,6,10],[9,10,11,12],[8,12,16],[13,15,16]]
theorem w225 : Wins g225 := branching (S:=[g13,g186,g216,g185,g224]) (c:=[0,0,10,0,0,0,10,0,272,10,524,10,784,272,0,272,1036]) (by decide +kernel) (push w13 (push w186 (push w216 (push w185 (push w224 emptyBook)))))
def g226 : Family := [[2,6,10],[13,14]]
theorem w226 : Wins g226 := branching (S:=[g14,g187]) (c:=[0,0,6,0,0,0,2,0,0,0,2,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w187 emptyBook))
def g227 : Family := [[2,6,10],[9,10,11,12],[8,12,16],[13,14,16]]
theorem w227 : Wins g227 := branching (S:=[g15,g186,g217,g185,g226]) (c:=[0,0,10,0,0,0,10,0,272,10,524,10,784,272,272,0,1036]) (by decide +kernel) (push w15 (push w186 (push w217 (push w185 (push w226 emptyBook)))))
def g228 : Family := [[5,6,7,8],[2,6]]
theorem w228 : Wins g228 := branching (S:=[[],g80]) (c:=[0,0,6,0,0,6,258,6,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g229 : Family := [[5,6,7,8],[2,6,10]]
theorem w229 : Wins g229 := branching (S:=[[],g80]) (c:=[0,0,6,0,0,6,258,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g230 : Family := [[5,6,7,8],[2,6,10],[7,10,13],[13,14,15]]
theorem w230 : Wins g230 := branching (S:=[g50,g206,g81,g199,g228,g84,g229]) (c:=[0,0,10,0,0,262,522,778,262,0,1037,0,0,1290,1549,1549,0]) (by decide +kernel) (push w50 (push w206 (push w81 (push w199 (push w228 (push w84 (push w229 emptyBook)))))))
def g231 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[7,10,13],[8,12,16],[13,14,15,16]]
theorem w231 : Wins g231 := branching (S:=[g17,g189,g193,g200,g207,g212,g219,g221,g223,g225,g227,g230]) (c:=[0,0,7,0,0,263,522,778,1036,1290,1543,1290,1799,2055,2311,2567,2828]) (by decide +kernel) (push w17 (push w189 (push w193 (push w200 (push w207 (push w212 (push w219 (push w221 (push w223 (push w225 (push w227 (push w230 emptyBook))))))))))))
def g232 : Family := [[2,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w232 : Wins g232 := branching (S:=[g18,g1,g19,g21,g20,g23,g24,g25,g26]) (c:=[0,0,10,0,266,0,0,0,522,10,770,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w21 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g233 : Family := [[2,10],[4,10,13],[13,14,15,16]]
theorem w233 : Wins g233 := branching (S:=[g3,g32,g5,g6,g7,g0]) (c:=[0,0,10,0,10,0,0,0,0,0,258,0,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w32 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g234 : Family := [[6,8],[2,6,10],[4,10,13],[13,14,15,16]]
theorem w234 : Wins g234 := branching (S:=[g31,g202,g233,g32,g138,g36,g38,g39]) (c:=[0,0,6,0,262,0,520,0,6,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w31 (push w202 (push w233 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g235 : Family := [[2,6,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w235 : Wins g235 := branching (S:=[g19,g158,g184,g185,g186,g188]) (c:=[0,0,10,0,268,0,10,0,0,10,524,10,784,1040,1040,1040,1292]) (by decide +kernel) (push w19 (push w158 (push w184 (push w185 (push w186 (push w188 emptyBook))))))
def g236 : Family := [[2,6,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w236 : Wins g236 := branching (S:=[g18,g1,g19,g184,g20,g23,g24,g25,g26]) (c:=[0,0,10,0,266,0,10,0,522,0,780,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w184 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g237 : Family := [[2,6],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w237 : Wins g237 := branching (S:=[g21,g184,g55,g57,g71,g75,g218]) (c:=[0,0,6,0,268,0,2,0,268,268,0,268,514,770,1026,1282,1548]) (by decide +kernel) (push w21 (push w184 (push w55 (push w57 (push w71 (push w75 (push w218 emptyBook)))))))
def g238 : Family := [[2,6,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w238 : Wins g238 := branching (S:=[g18,g1,g19,g184,g20,g23,g24,g25,g26]) (c:=[0,0,10,0,266,0,10,0,522,10,780,0,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w184 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g239 : Family := [[2,6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w239 : Wins g239 := branching (S:=[g20,g185,g55,g62,g63,g64,g65]) (c:=[0,0,10,0,272,0,10,0,272,10,514,10,0,778,1034,1290,1546]) (by decide +kernel) (push w20 (push w185 (push w55 (push w62 (push w63 (push w64 (push w65 emptyBook)))))))
def g240 : Family := [[4,8]]
theorem w240 : Wins g240 := branching (S:=[[]]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g241 : Family := [[2,6,10],[9,10,11,12],[4,8,12]]
theorem w241 : Wins g241 := branching (S:=[g22,g187,g213,g240]) (c:=[0,0,10,0,268,0,10,0,268,10,524,10,778,0,0,0,0]) (by decide +kernel) (push w22 (push w187 (push w213 (push w240 emptyBook))))
def g242 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w242 : Wins g242 := branching (S:=[g23,g186,g57,g62,g241]) (c:=[0,0,10,0,272,0,10,0,272,10,514,10,778,0,272,272,1038]) (by decide +kernel) (push w23 (push w186 (push w57 (push w62 (push w241 emptyBook)))))
def g243 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w243 : Wins g243 := branching (S:=[g24,g186,g71,g63,g241]) (c:=[0,0,10,0,272,0,10,0,272,10,514,10,778,272,0,272,1037]) (by decide +kernel) (push w24 (push w186 (push w71 (push w63 (push w241 emptyBook)))))
def g244 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w244 : Wins g244 := branching (S:=[g25,g186,g75,g64,g241]) (c:=[0,0,10,0,272,0,10,0,272,10,514,10,778,272,272,0,1037]) (by decide +kernel) (push w25 (push w186 (push w75 (push w64 (push w241 emptyBook)))))
def g245 : Family := [[2,6,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w245 : Wins g245 := branching (S:=[g26,g188,g218,g65,g241]) (c:=[0,0,10,0,268,0,10,0,268,10,524,10,778,1038,1037,1037,0]) (by decide +kernel) (push w26 (push w188 (push w218 (push w65 (push w241 emptyBook)))))
def g246 : Family := [[6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w246 : Wins g246 := branching (S:=[g27,g189,g232,g234,g235,g236,g237,g238,g239,g242,g243,g244,g245]) (c:=[0,0,7,0,263,0,519,780,1031,1287,1543,1799,2055,2311,2567,2823,3079]) (by decide +kernel) (push w27 (push w189 (push w232 (push w234 (push w235 (push w236 (push w237 (push w238 (push w239 (push w242 (push w243 (push w244 (push w245 emptyBook)))))))))))))
def g247 : Family := [[9,10,11,12],[10,13],[13,14,15,16]]
theorem w247 : Wins g247 := branching (S:=[g3,g56,g5,g89]) (c:=[0,0,0,0,0,0,0,0,0,10,269,10,10,522,781,781,781]) (by decide +kernel) (push w3 (push w56 (push w5 (push w89 emptyBook))))
def g248 : Family := [[9,10,11,12],[4,10,13],[13,14,15,16]]
theorem w248 : Wins g248 := branching (S:=[g3,g56,g5,g89]) (c:=[0,0,0,0,10,0,0,0,0,10,269,10,10,522,781,781,781]) (by decide +kernel) (push w3 (push w56 (push w5 (push w89 emptyBook))))
def g249 : Family := [[9,10,11,12],[4,10,13],[4,12,16],[13,14,15,16]]
theorem w249 : Wins g249 := branching (S:=[g2,g95,g96,g97,g98,g99,g100,g101,g102]) (c:=[0,0,0,0,10,0,0,0,0,260,516,772,1028,1284,1540,1796,2052]) (by decide +kernel) (push w2 (push w95 (push w96 (push w97 (push w98 (push w99 (push w100 (push w101 (push w102 emptyBook)))))))))
def g250 : Family := [[10,11,12],[4,10,13],[13,14,15,16]]
theorem w250 : Wins g250 := branching (S:=[g3,g128,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,0,0,0,269,10,10,522,778,1034,1290]) (by decide +kernel) (push w3 (push w128 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g251 : Family := [[5,8],[9,11,12],[13,14,15,16]]
theorem w251 : Wins g251 := branching (S:=[g96,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,0,0,0,8,0,0,5,261,0,517,773,1029,1285,1541,1797]) (by decide +kernel) (push w96 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook))))))))
def g252 : Family := [[9,12]]
theorem w252 : Wins g252 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,12,0,0,9,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g253 : Family := [[9,10,12],[4,10,13],[13,14,15,16]]
theorem w253 : Wins g253 := branching (S:=[g3,g252,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,0,0,10,269,0,10,522,778,1034,1290]) (by decide +kernel) (push w3 (push w252 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g254 : Family := [[9,10,11],[4,10,13],[13,14,15,16]]
theorem w254 : Wins g254 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,0,0,10,269,10,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g255 : Family := [[5,8],[9,10,11,12],[14,15,16]]
theorem w255 : Wins g255 := branching (S:=[g99,g144,g153,g160,g166,g171,g172,g173]) (c:=[0,0,0,0,0,8,0,0,5,261,517,773,1029,0,1285,1541,1797]) (by decide +kernel) (push w99 (push w144 (push w153 (push w160 (push w166 (push w171 (push w172 (push w173 emptyBook))))))))
def g256 : Family := [[9,10,11,12],[4,10,13],[13,15,16]]
theorem w256 : Wins g256 := branching (S:=[g89,g6,g56,g35]) (c:=[0,0,0,0,13,0,0,0,0,266,525,266,266,778,0,13,13]) (by decide +kernel) (push w89 (push w6 (push w56 (push w35 emptyBook))))
def g257 : Family := [[9,10,11,12],[4,10,13],[13,14,16]]
theorem w257 : Wins g257 := branching (S:=[g89,g7,g56,g37]) (c:=[0,0,0,0,13,0,0,0,0,266,525,266,266,778,13,0,13]) (by decide +kernel) (push w89 (push w7 (push w56 (push w37 emptyBook))))
def g258 : Family := [[9,10,11,12],[4,10,13],[13,14,15]]
theorem w258 : Wins g258 := branching (S:=[g89,g0,g56,g10]) (c:=[0,0,0,0,13,0,0,0,0,266,525,266,266,778,13,13,0]) (by decide +kernel) (push w89 (push w0 (push w56 (push w10 emptyBook))))
def g259 : Family := [[5,8],[9,10,11,12],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w259 : Wins g259 := branching (S:=[g247,g248,g249,g250,g251,g253,g254,g255,g256,g257,g258]) (c:=[0,0,0,0,8,264,0,0,517,776,1028,1288,1544,1796,2056,2312,2568]) (by decide +kernel) (push w247 (push w248 (push w249 (push w250 (push w251 (push w253 (push w254 (push w255 (push w256 (push w257 (push w258 emptyBook)))))))))))
def g260 : Family := [[2,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w260 : Wins g260 := branching (S:=[g19,g2,g41,g42,g43,g44,g45,g46]) (c:=[0,0,10,0,266,0,0,0,0,10,514,10,778,1034,1290,1546,1802]) (by decide +kernel) (push w19 (push w2 (push w41 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g261 : Family := [[5,7,8],[2,7,12],[4,8,12,16],[13,14,15,16]]
theorem w261 : Wins g261 := branching (S:=[g18,g1,g190,g19,g20,g23,g24,g25,g26]) (c:=[0,0,7,0,263,7,0,520,775,0,0,0,1031,1287,1543,1799,2055]) (by decide +kernel) (push w18 (push w1 (push w190 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g262 : Family := [[5,8]]
theorem w262 : Wins g262 := branching (S:=[[]]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g263 : Family := [[5,7,8],[4,7,13],[13,14,15,16]]
theorem w263 : Wins g263 := branching (S:=[g3,g262,g5,g6,g7,g0]) (c:=[0,0,0,0,7,7,0,269,7,0,0,0,0,519,775,1031,1287]) (by decide +kernel) (push w3 (push w262 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g264 : Family := [[5,7,8],[13,14,15,16]]
theorem w264 : Wins g264 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,261,517,773,1029]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g265 : Family := [[5,7,8],[14,15,16]]
theorem w265 : Wins g265 := branching (S:=[g5,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w80 emptyBook))
def g266 : Family := [[5,7,8],[13,15,16]]
theorem w266 : Wins g266 := branching (S:=[g6,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w80 emptyBook))
def g267 : Family := [[5,7,8],[13,14,16]]
theorem w267 : Wins g267 := branching (S:=[g7,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w80 emptyBook))
def g268 : Family := [[5,7,8],[9,11],[13,14,15,16]]
theorem w268 : Wins g268 := branching (S:=[g152,g264,g265,g266,g267,g81]) (c:=[0,0,0,0,0,7,0,5,5,267,0,265,0,521,777,1033,1289]) (by decide +kernel) (push w152 (push w264 (push w265 (push w266 (push w267 (push w81 emptyBook))))))
def g269 : Family := [[5,7,8],[9,11,12]]
theorem w269 : Wins g269 := branching (S:=[g56,g80]) (c:=[0,0,0,0,0,7,0,5,5,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w80 emptyBook))
def g270 : Family := [[5,7,8],[9,11,12],[13,14,15]]
theorem w270 : Wins g270 := branching (S:=[g156,g81,g269]) (c:=[0,0,0,0,0,7,0,5,5,267,0,265,265,526,525,525,0]) (by decide +kernel) (push w156 (push w81 (push w269 emptyBook)))
def g271 : Family := [[5,7,8],[9,11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w271 : Wins g271 := branching (S:=[g8,g21,g251,g41,g263,g268,g57,g71,g75,g270]) (c:=[0,0,0,0,7,263,0,516,775,1036,0,1036,1284,1543,1799,2055,2308]) (by decide +kernel) (push w8 (push w21 (push w251 (push w41 (push w263 (push w268 (push w57 (push w71 (push w75 (push w270 emptyBook))))))))))
def g272 : Family := [[9,10,11],[7,10,13],[13,14,15,16]]
theorem w272 : Wins g272 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,10,0,10,269,10,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g273 : Family := [[9,10,11],[4,7,10,13],[13,14,15,16]]
theorem w273 : Wins g273 := branching (S:=[g3,g53,g5,g6,g7,g0]) (c:=[0,0,0,0,10,0,0,10,0,10,265,10,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w53 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g274 : Family := [[9,10],[13,14,15,16]]
theorem w274 : Wins g274 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,265,521,777,1033]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g275 : Family := [[5,7],[9,10,11],[13,14,15,16]]
theorem w275 : Wins g275 := branching (S:=[g98,g142,g152,g274,g166,g167,g168,g169]) (c:=[0,0,0,0,0,7,0,5,0,261,517,773,0,1029,1285,1541,1797]) (by decide +kernel) (push w98 (push w142 (push w152 (push w274 (push w166 (push w167 (push w168 (push w169 emptyBook))))))))
def g276 : Family := [[5,7]]
theorem w276 : Wins g276 := branching (S:=[[]]) (c:=[0,0,0,0,0,7,0,5,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g277 : Family := [[5,7,8],[4,8,16],[13,14,15,16]]
theorem w277 : Wins g277 := branching (S:=[g3,g276,g5,g6,g7,g0]) (c:=[0,0,0,0,8,8,0,8,272,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w276 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g278 : Family := [[5,7,8],[9,10,11]]
theorem w278 : Wins g278 := branching (S:=[g165,g80]) (c:=[0,0,0,0,0,7,0,5,5,266,265,265,0,0,0,0,0]) (by decide +kernel) (push w165 (push w80 emptyBook))
def g279 : Family := [[5,7,8],[9,10,11],[14,15,16]]
theorem w279 : Wins g279 := branching (S:=[g166,g265,g278]) (c:=[0,0,0,0,0,7,0,5,5,266,265,265,0,0,527,526,526]) (by decide +kernel) (push w166 (push w265 (push w278 emptyBook)))
def g280 : Family := [[9,10,11],[4,7,10,13],[13,15,16]]
theorem w280 : Wins g280 := branching (S:=[g6,g4,g35,g165]) (c:=[0,0,0,0,10,0,0,10,0,10,269,10,0,522,0,781,781]) (by decide +kernel) (push w6 (push w4 (push w35 (push w165 emptyBook))))
def g281 : Family := [[9,10,11],[4,7,10,13],[13,14,16]]
theorem w281 : Wins g281 := branching (S:=[g7,g4,g37,g165]) (c:=[0,0,0,0,10,0,0,10,0,10,269,10,0,522,781,0,781]) (by decide +kernel) (push w7 (push w4 (push w37 (push w165 emptyBook))))
def g282 : Family := [[9,10,11],[4,7,10,13],[13,14,15]]
theorem w282 : Wins g282 := branching (S:=[g0,g4,g10,g165]) (c:=[0,0,0,0,10,0,0,10,0,10,269,10,0,522,781,781,0]) (by decide +kernel) (push w0 (push w4 (push w10 (push w165 emptyBook))))
def g283 : Family := [[5,7,8],[9,10,11],[4,7,10,13],[4,8,16],[13,14,15,16]]
theorem w283 : Wins g283 := branching (S:=[g272,g273,g254,g275,g277,g268,g279,g280,g281,g282]) (c:=[0,0,0,0,8,264,0,520,772,1034,1284,1034,0,1540,1800,2056,2312]) (by decide +kernel) (push w272 (push w273 (push w254 (push w275 (push w277 (push w268 (push w279 (push w280 (push w281 (push w282 emptyBook))))))))))
def g284 : Family := [[5,7,8],[2,7,12]]
theorem w284 : Wins g284 := branching (S:=[[],g262]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,7,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g285 : Family := [[5,7,8],[2,7,12],[4,8,12,16],[14,15,16]]
theorem w285 : Wins g285 := branching (S:=[g23,g11,g149,g43,g62,g284,g69]) (c:=[0,0,7,0,263,7,0,520,775,0,0,0,1031,0,1296,1296,1543]) (by decide +kernel) (push w23 (push w11 (push w149 (push w43 (push w62 (push w284 (push w69 emptyBook)))))))
def g286 : Family := [[2,12],[13,15,16]]
theorem w286 : Wins g286 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,258,0,514,770]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g287 : Family := [[5,7,8],[2,7,12],[4,8,12,16],[13,15,16]]
theorem w287 : Wins g287 := branching (S:=[g24,g13,g286,g44,g63,g284,g73]) (c:=[0,0,7,0,263,7,0,520,775,0,0,0,1031,1296,0,1296,1543]) (by decide +kernel) (push w24 (push w13 (push w286 (push w44 (push w63 (push w284 (push w73 emptyBook)))))))
def g288 : Family := [[2,12],[13,14,16]]
theorem w288 : Wins g288 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,258,514,0,770]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g289 : Family := [[5,7,8],[2,7,12],[4,8,12,16],[13,14,16]]
theorem w289 : Wins g289 := branching (S:=[g25,g15,g288,g45,g64,g284,g76]) (c:=[0,0,7,0,263,7,0,520,775,0,0,0,1031,1296,1296,0,1543]) (by decide +kernel) (push w25 (push w15 (push w288 (push w45 (push w64 (push w284 (push w76 emptyBook)))))))
def g290 : Family := [[2,12],[13,14,15]]
theorem w290 : Wins g290 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,258,514,770,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g291 : Family := [[5,7,8],[2,7,12],[4,8,12],[13,14,15]]
theorem w291 : Wins g291 := branching (S:=[g26,g192,g290,g46,g65,g69,g73,g76]) (c:=[0,0,7,0,264,7,0,520,775,0,0,0,1031,1287,1543,1799,0]) (by decide +kernel) (push w26 (push w192 (push w290 (push w46 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g292 : Family := [[5,7,8],[2,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w292 : Wins g292 := branching (S:=[g29,g193,g232,g259,g260,g261,g271,g283,g285,g287,g289,g291]) (c:=[0,0,10,0,266,519,0,770,1031,1290,1538,1290,1794,2058,2314,2570,2826]) (by decide +kernel) (push w29 (push w193 (push w232 (push w259 (push w260 (push w261 (push w271 (push w283 (push w285 (push w287 (push w289 (push w291 emptyBook))))))))))))
def g293 : Family := [[5,6],[2,6,10],[4,10,13],[13,14,15,16]]
theorem w293 : Wins g293 := branching (S:=[g31,g202,g233,g32,g138,g36,g38,g39]) (c:=[0,0,6,0,262,6,517,0,0,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w31 (push w202 (push w233 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g294 : Family := [[5,6,8],[2,6,10],[4,10,13],[13,14,15,16]]
theorem w294 : Wins g294 := branching (S:=[g31,g30,g28,g32,g34,g36,g38,g39]) (c:=[0,0,6,0,266,6,522,0,6,0,774,0,0,1034,1286,1542,1798]) (by decide +kernel) (push w31 (push w30 (push w28 (push w32 (push w34 (push w36 (push w38 (push w39 emptyBook))))))))
def g295 : Family := [[5,6,8],[9,11,12],[8,12,16]]
theorem w295 : Wins g295 := branching (S:=[g56,g195,g33,g4]) (c:=[0,0,0,0,0,8,8,0,268,524,0,524,776,0,0,0,8]) (by decide +kernel) (push w56 (push w195 (push w33 (push w4 emptyBook))))
def g296 : Family := [[6,8],[9,11,12],[13,14,15,16]]
theorem w296 : Wins g296 := branching (S:=[g96,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,0,0,0,0,8,0,6,262,0,518,774,1030,1286,1542,1798]) (by decide +kernel) (push w96 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook))))))))
def g297 : Family := [[5,6],[9,11,12],[13,14,15,16]]
theorem w297 : Wins g297 := branching (S:=[g96,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,0,0,0,6,5,0,0,261,0,517,773,1029,1285,1541,1797]) (by decide +kernel) (push w96 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook))))))))
def g298 : Family := [[5,6,8],[11,12],[13,14,15,16]]
theorem w298 : Wins g298 := branching (S:=[g140,g30,g34,g197,g198,g199]) (c:=[0,0,0,0,0,6,5,0,5,0,0,268,267,523,779,1035,1291]) (by decide +kernel) (push w140 (push w30 (push w34 (push w197 (push w198 (push w199 emptyBook))))))
def g299 : Family := [[5,6,8],[9,12],[13,14,15,16]]
theorem w299 : Wins g299 := branching (S:=[g151,g30,g34,g197,g198,g199]) (c:=[0,0,0,0,0,6,5,0,5,268,0,0,265,521,777,1033,1289]) (by decide +kernel) (push w151 (push w30 (push w34 (push w197 (push w198 (push w199 emptyBook))))))
def g300 : Family := [[5,6,8],[9,11],[13,14,15,16]]
theorem w300 : Wins g300 := branching (S:=[g152,g30,g34,g197,g198,g199]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,0,521,777,1033,1289]) (by decide +kernel) (push w152 (push w30 (push w34 (push w197 (push w198 (push w199 emptyBook))))))
def g301 : Family := [[5,6,8],[9,11,12]]
theorem w301 : Wins g301 := branching (S:=[g56,g33]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w33 emptyBook))
def g302 : Family := [[5,6,8],[9,11,12],[14,15,16]]
theorem w302 : Wins g302 := branching (S:=[g153,g34,g301]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,0,527,526,526]) (by decide +kernel) (push w153 (push w34 (push w301 emptyBook)))
def g303 : Family := [[5,6,8],[9,11,12],[4,8,12,16]]
theorem w303 : Wins g303 := branching (S:=[g56,g195,g33,g4]) (c:=[0,0,0,0,8,8,8,0,268,524,0,524,776,0,0,0,8]) (by decide +kernel) (push w56 (push w195 (push w33 (push w4 emptyBook))))
def g304 : Family := [[5,6,8],[9,11,12],[13,14,15]]
theorem w304 : Wins g304 := branching (S:=[g156,g199,g301]) (c:=[0,0,0,0,0,6,5,0,5,267,0,265,265,526,525,525,0]) (by decide +kernel) (push w156 (push w199 (push w301 emptyBook)))
def g305 : Family := [[5,6,8],[9,11,12],[4,13],[4,8,12,16],[13,14,15,16]]
theorem w305 : Wins g305 := branching (S:=[g295,g296,g251,g297,g298,g299,g300,g302,g303,g304]) (c:=[0,0,0,0,13,260,516,0,772,1028,0,1284,1540,1796,2061,2061,2308]) (by decide +kernel) (push w295 (push w296 (push w251 (push w297 (push w298 (push w299 (push w300 (push w302 (push w303 (push w304 emptyBook))))))))))
def g306 : Family := [[9,10,11],[10,13],[13,14,15,16]]
theorem w306 : Wins g306 := branching (S:=[g3,g4,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,10,269,10,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w4 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g307 : Family := [[5,6],[9,10,11],[13,14,15,16]]
theorem w307 : Wins g307 := branching (S:=[g98,g142,g152,g274,g166,g167,g168,g169]) (c:=[0,0,0,0,0,6,5,0,0,261,517,773,0,1029,1285,1541,1797]) (by decide +kernel) (push w98 (push w142 (push w152 (push w274 (push w166 (push w167 (push w168 (push w169 emptyBook))))))))
def g308 : Family := [[5,6,8],[4,8,16],[13,14,15,16]]
theorem w308 : Wins g308 := branching (S:=[g3,g195,g5,g6,g7,g0]) (c:=[0,0,0,0,8,8,8,0,272,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w195 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g309 : Family := [[5,6,8],[9,10,11]]
theorem w309 : Wins g309 := branching (S:=[g165,g33]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,0,0,0,0]) (by decide +kernel) (push w165 (push w33 emptyBook))
def g310 : Family := [[5,6,8],[9,10,11],[14,15,16]]
theorem w310 : Wins g310 := branching (S:=[g166,g34,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,0,527,526,526]) (by decide +kernel) (push w166 (push w34 (push w309 emptyBook)))
def g311 : Family := [[5,6,8],[9,10,11],[13,15,16]]
theorem w311 : Wins g311 := branching (S:=[g167,g197,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,527,0,525,525]) (by decide +kernel) (push w167 (push w197 (push w309 emptyBook)))
def g312 : Family := [[5,6,8],[9,10,11],[13,14,16]]
theorem w312 : Wins g312 := branching (S:=[g168,g198,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,526,525,0,525]) (by decide +kernel) (push w168 (push w198 (push w309 emptyBook)))
def g313 : Family := [[5,6,8],[9,10,11],[13,14,15]]
theorem w313 : Wins g313 := branching (S:=[g169,g199,g309]) (c:=[0,0,0,0,0,6,5,0,5,266,265,265,0,526,525,525,0]) (by decide +kernel) (push w169 (push w199 (push w309 emptyBook)))
def g314 : Family := [[5,6,8],[9,10,11],[4,10,13],[4,8,16],[13,14,15,16]]
theorem w314 : Wins g314 := branching (S:=[g306,g254,g307,g308,g300,g310,g311,g312,g313]) (c:=[0,0,0,0,8,264,264,0,516,778,1028,778,0,1284,1540,1796,2052]) (by decide +kernel) (push w306 (push w254 (push w307 (push w308 (push w300 (push w310 (push w311 (push w312 (push w313 emptyBook)))))))))
def g315 : Family := [[5,6],[14,15,16]]
theorem w315 : Wins g315 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,0,261,517,773]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g316 : Family := [[5,6,8],[4,8,16],[14,15,16]]
theorem w316 : Wins g316 := branching (S:=[g5,g195,g33,g10]) (c:=[0,0,0,0,8,8,8,0,272,0,0,0,0,0,528,528,776]) (by decide +kernel) (push w5 (push w195 (push w33 (push w10 emptyBook))))
def g317 : Family := [[5,6,8],[15,16]]
theorem w317 : Wins g317 := branching (S:=[g35,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w33 emptyBook))
def g318 : Family := [[5,6,8],[14,16]]
theorem w318 : Wins g318 := branching (S:=[g37,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w33 emptyBook))
def g319 : Family := [[5,6,8],[14,15]]
theorem w319 : Wins g319 := branching (S:=[g10,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w33 emptyBook))
def g320 : Family := [[5,6,8],[2,12],[4,8,12,16],[14,15,16]]
theorem w320 : Wins g320 := branching (S:=[g34,g149,g315,g316,g317,g318,g319]) (c:=[0,0,12,0,12,264,264,0,524,0,0,0,770,0,1036,1292,1548]) (by decide +kernel) (push w34 (push w149 (push w315 (push w316 (push w317 (push w318 (push w319 emptyBook)))))))
def g321 : Family := [[5,8],[13,15,16]]
theorem w321 : Wins g321 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,261,0,517,773]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g322 : Family := [[4,13],[13,15,16]]
theorem w322 : Wins g322 := branching (S:=[[],g35]) (c:=[0,0,0,0,13,0,0,0,0,0,0,0,0,260,0,13,13]) (by decide +kernel) (push noGoals (push w35 emptyBook))
def g323 : Family := [[5,6,8],[2,6,10]]
theorem w323 : Wins g323 := branching (S:=[[],g262]) (c:=[0,0,6,0,0,6,258,0,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g324 : Family := [[5,6,8],[2,6,10],[4,10,13],[13,15,16]]
theorem w324 : Wins g324 := branching (S:=[g36,g197,g321,g322,g317,g323]) (c:=[0,0,6,0,266,6,522,0,6,0,774,0,0,1034,0,1293,1293]) (by decide +kernel) (push w36 (push w197 (push w321 (push w322 (push w317 (push w323 emptyBook))))))
def g325 : Family := [[5,8],[13,14,16]]
theorem w325 : Wins g325 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,261,517,0,773]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g326 : Family := [[5,6,8],[2,6,10],[4,10,13],[13,14,16]]
theorem w326 : Wins g326 := branching (S:=[g38,g198,g325,g124,g318,g323]) (c:=[0,0,6,0,266,6,522,0,6,0,774,0,0,1034,1293,0,1293]) (by decide +kernel) (push w38 (push w198 (push w325 (push w124 (push w318 (push w323 emptyBook))))))
def g327 : Family := [[5,8],[13,14,15]]
theorem w327 : Wins g327 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,261,517,773,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g328 : Family := [[4,13],[13,14,15]]
theorem w328 : Wins g328 := branching (S:=[[],g10]) (c:=[0,0,0,0,13,0,0,0,0,0,0,0,0,260,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g329 : Family := [[5,6,8],[2,6,10],[4,10,13],[13,14,15]]
theorem w329 : Wins g329 := branching (S:=[g39,g199,g327,g328,g319,g323]) (c:=[0,0,6,0,266,6,522,0,6,0,774,0,0,1034,1293,1293,0]) (by decide +kernel) (push w39 (push w199 (push w327 (push w328 (push w319 (push w323 emptyBook))))))
def g330 : Family := [[5,6,8],[2,6,10],[2,12],[9,10,11,12],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w330 : Wins g330 := branching (S:=[g40,g200,g234,g259,g293,g294,g305,g314,g320,g324,g326,g329]) (c:=[0,0,12,0,266,524,770,0,1036,1292,1538,1292,1794,2058,2316,2572,2828]) (by decide +kernel) (push w40 (push w200 (push w234 (push w259 (push w293 (push w294 (push w305 (push w314 (push w320 (push w324 (push w326 (push w329 emptyBook))))))))))))
def g331 : Family := [[4,7,10,13],[13,14,15,16]]
theorem w331 : Wins g331 := branching (S:=[[],g5]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,260,13,13,13]) (by decide +kernel) (push noGoals (push w5 emptyBook))
def g332 : Family := [[4,7,10],[14,15,16]]
theorem w332 : Wins g332 := branching (S:=[g5,g78]) (c:=[0,0,0,0,7,0,0,4,0,0,4,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w78 emptyBook))
def g333 : Family := [[4,7,10,13],[13,15,16]]
theorem w333 : Wins g333 := branching (S:=[[],g78]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,271,0,13,13]) (by decide +kernel) (push noGoals (push w78 emptyBook))
def g334 : Family := [[4,7,10,13],[13,14,16]]
theorem w334 : Wins g334 := branching (S:=[[],g78]) (c:=[0,0,0,0,13,0,0,13,0,0,13,0,0,270,13,0,13]) (by decide +kernel) (push noGoals (push w78 emptyBook))
def g335 : Family := [[5,6,7],[2,6,10],[4,7,10,13],[13,14,15,16]]
theorem w335 : Wins g335 := branching (S:=[g331,g201,g104,g31,g53,g332,g333,g334,g79]) (c:=[0,0,6,0,262,6,519,774,0,0,1030,0,0,1286,1542,1798,2054]) (by decide +kernel) (push w331 (push w201 (push w104 (push w31 (push w53 (push w332 (push w333 (push w334 (push w79 emptyBook)))))))))
def g336 : Family := [[2,6],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w336 : Wins g336 := branching (S:=[g41,g184,g214,g215,g216,g217,g218]) (c:=[0,0,6,0,268,0,2,0,0,268,0,268,528,780,1036,1292,1548]) (by decide +kernel) (push w41 (push w184 (push w214 (push w215 (push w216 (push w217 (push w218 emptyBook)))))))
def g337 : Family := [[2,6,10],[9,10,11],[4,16],[13,14,15,16]]
theorem w337 : Wins g337 := branching (S:=[g42,g185,g214,g220]) (c:=[0,0,10,0,272,0,10,0,0,10,528,10,0,272,272,272,772]) (by decide +kernel) (push w42 (push w185 (push w214 (push w220 emptyBook))))
def g338 : Family := [[2,6,10],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w338 : Wins g338 := branching (S:=[g43,g186,g215,g185,g222]) (c:=[0,0,10,0,272,0,10,0,0,10,524,10,784,0,272,272,1036]) (by decide +kernel) (push w43 (push w186 (push w215 (push w185 (push w222 emptyBook)))))
def g339 : Family := [[2,6,10],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w339 : Wins g339 := branching (S:=[g44,g186,g216,g185,g224]) (c:=[0,0,10,0,272,0,10,0,0,10,524,10,784,272,0,272,1036]) (by decide +kernel) (push w44 (push w186 (push w216 (push w185 (push w224 emptyBook)))))
def g340 : Family := [[2,6,10],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w340 : Wins g340 := branching (S:=[g45,g186,g217,g185,g226]) (c:=[0,0,10,0,272,0,10,0,0,10,524,10,784,272,272,0,1036]) (by decide +kernel) (push w45 (push w186 (push w217 (push w185 (push w226 emptyBook)))))
def g341 : Family := [[2,10],[13,14,15]]
theorem w341 : Wins g341 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,10,0,0,0,0,0,0,0,2,0,0,258,514,770,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g342 : Family := [[4,7,10],[14,15]]
theorem w342 : Wins g342 := branching (S:=[g10,g78]) (c:=[0,0,0,0,7,0,0,4,0,0,4,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w78 emptyBook))
def g343 : Family := [[5,6,7],[2,6,10]]
theorem w343 : Wins g343 := branching (S:=[[],g276]) (c:=[0,0,6,0,0,6,258,6,0,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w276 emptyBook))
def g344 : Family := [[5,6,7],[2,6,10],[4,7,10,13],[13,14,15]]
theorem w344 : Wins g344 := branching (S:=[g79,g206,g341,g39,g60,g342,g343]) (c:=[0,0,6,0,262,6,519,774,0,0,1030,0,0,1286,1549,1549,0]) (by decide +kernel) (push w79 (push w206 (push w341 (push w39 (push w60 (push w342 (push w343 emptyBook)))))))
def g345 : Family := [[5,6,7],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,12,16],[13,14,15,16]]
theorem w345 : Wins g345 := branching (S:=[g47,g207,g235,g260,g293,g335,g336,g337,g338,g339,g340,g344]) (c:=[0,0,7,0,268,519,775,1036,0,1292,1543,1292,1799,2055,2311,2567,2828]) (by decide +kernel) (push w47 (push w207 (push w235 (push w260 (push w293 (push w335 (push w336 (push w337 (push w338 (push w339 (push w340 (push w344 emptyBook))))))))))))
def g346 : Family := [[4,7],[14,15,16]]
theorem w346 : Wins g346 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,7,0,0,4,0,0,0,0,0,0,260,516,772]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g347 : Family := [[5,6,7,8],[2,6],[4,7,13],[13,14,15,16]]
theorem w347 : Wins g347 := branching (S:=[g53,g52,g263,g32,g346,g58,g59,g60]) (c:=[0,0,6,0,262,6,514,774,6,0,0,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w53 (push w52 (push w263 (push w32 (push w346 (push w58 (push w59 (push w60 emptyBook))))))))
def g348 : Family := [[5,6,7,8],[2,7,12],[4,8,12,16],[13,14,15,16]]
theorem w348 : Wins g348 := branching (S:=[g18,g49,g30,g19,g20,g23,g24,g25,g50]) (c:=[0,0,7,0,268,7,7,524,775,0,0,0,1031,1287,1543,1799,2060]) (by decide +kernel) (push w18 (push w49 (push w30 (push w19 (push w20 (push w23 (push w24 (push w25 (push w50 emptyBook)))))))))
def g349 : Family := [[5,6,7,8],[2,7],[4,8,16],[13,14,15,16]]
theorem w349 : Wins g349 := branching (S:=[g20,g9,g308,g42,g62,g63,g64,g65]) (c:=[0,0,7,0,263,7,7,514,775,0,0,0,0,1031,1287,1543,1799]) (by decide +kernel) (push w20 (push w9 (push w308 (push w42 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g350 : Family := [[5,6,7,8],[2,7,12]]
theorem w350 : Wins g350 := branching (S:=[[],g33]) (c:=[0,0,7,0,0,7,7,258,7,0,0,0,7,0,0,0,0]) (by decide +kernel) (push noGoals (push w33 emptyBook))
def g351 : Family := [[5,6,7,8],[2,7,12],[4,8,12,16],[14,15,16]]
theorem w351 : Wins g351 := branching (S:=[g23,g209,g34,g43,g62,g350,g84]) (c:=[0,0,7,0,268,7,7,524,775,0,0,0,1031,0,1296,1296,1548]) (by decide +kernel) (push w23 (push w209 (push w34 (push w43 (push w62 (push w350 (push w84 emptyBook)))))))
def g352 : Family := [[5,6,7,8],[13,15]]
theorem w352 : Wins g352 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,13,269,525,781,0,0,0,0,1039,0,1037,0]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g353 : Family := [[5,6,7,8],[2,7,12],[4,8,12,16],[13,15,16]]
theorem w353 : Wins g353 := branching (S:=[g24,g210,g197,g44,g63,g350,g352]) (c:=[0,0,7,0,268,7,7,524,775,0,0,0,1031,1296,0,1296,1548]) (by decide +kernel) (push w24 (push w210 (push w197 (push w44 (push w63 (push w350 (push w352 emptyBook)))))))
def g354 : Family := [[5,6,7,8],[13,14]]
theorem w354 : Wins g354 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,13,269,525,781,0,0,0,0,1038,1037,0,0]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g355 : Family := [[5,6,7,8],[2,7,12],[4,8,12,16],[13,14,16]]
theorem w355 : Wins g355 := branching (S:=[g25,g211,g198,g45,g64,g350,g354]) (c:=[0,0,7,0,268,7,7,524,775,0,0,0,1031,1296,1296,0,1548]) (by decide +kernel) (push w25 (push w211 (push w198 (push w45 (push w64 (push w350 (push w354 emptyBook)))))))
def g356 : Family := [[5,6,7,8],[2,6,10],[4,7,10,13],[13,14,15]]
theorem w356 : Wins g356 := branching (S:=[g79,g50,g81,g39,g60,g84,g229]) (c:=[0,0,6,0,266,6,522,774,6,0,1030,0,0,1290,1549,1549,0]) (by decide +kernel) (push w79 (push w50 (push w81 (push w39 (push w60 (push w84 (push w229 emptyBook)))))))
def g357 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w357 : Wins g357 := branching (S:=[g51,g212,g236,g261,g294,g335,g347,g348,g349,g351,g353,g355,g356]) (c:=[0,0,10,0,266,519,778,1036,1292,0,1548,1802,2058,2314,2570,2826,3084]) (by decide +kernel) (push w51 (push w212 (push w236 (push w261 (push w294 (push w335 (push w347 (push w348 (push w349 (push w351 (push w353 (push w355 (push w356 emptyBook)))))))))))))
def g358 : Family := [[9,11],[8,16],[13,14,15,16]]
theorem w358 : Wins g358 := branching (S:=[g4,g9,g54]) (c:=[0,0,0,0,0,0,0,0,16,267,0,265,0,16,16,16,520]) (by decide +kernel) (push w4 (push w9 (push w54 emptyBook)))
def g359 : Family := [[6,7,8],[13,14,15,16]]
theorem w359 : Wins g359 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,262,518,774,1030]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g360 : Family := [[6,7,8],[14,15,16]]
theorem w360 : Wins g360 := branching (S:=[g5,g82]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w82 emptyBook))
def g361 : Family := [[6,7,8],[13,15,16]]
theorem w361 : Wins g361 := branching (S:=[g6,g82]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w82 emptyBook))
def g362 : Family := [[6,7,8],[13,14,16]]
theorem w362 : Wins g362 := branching (S:=[g7,g82]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w82 emptyBook))
def g363 : Family := [[6,7,8],[13,14,15]]
theorem w363 : Wins g363 := branching (S:=[g0,g82]) (c:=[0,0,0,0,0,0,7,6,6,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w82 emptyBook))
def g364 : Family := [[6,7,8],[9,11],[13,14,15,16]]
theorem w364 : Wins g364 := branching (S:=[g152,g359,g360,g361,g362,g363]) (c:=[0,0,0,0,0,0,7,6,6,267,0,265,0,521,777,1033,1289]) (by decide +kernel) (push w152 (push w359 (push w360 (push w361 (push w362 (push w363 emptyBook))))))
def g365 : Family := [[5,6,7],[14,15,16]]
theorem w365 : Wins g365 := branching (S:=[g5,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w83 emptyBook))
def g366 : Family := [[5,6,7],[13,15,16]]
theorem w366 : Wins g366 := branching (S:=[g6,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w83 emptyBook))
def g367 : Family := [[5,6,7],[13,14,16]]
theorem w367 : Wins g367 := branching (S:=[g7,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w83 emptyBook))
def g368 : Family := [[5,6,7],[13,14,15]]
theorem w368 : Wins g368 := branching (S:=[g0,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w83 emptyBook))
def g369 : Family := [[5,6,7],[9,11],[13,14,15,16]]
theorem w369 : Wins g369 := branching (S:=[g152,g208,g365,g366,g367,g368]) (c:=[0,0,0,0,0,6,5,5,0,267,0,265,0,521,777,1033,1289]) (by decide +kernel) (push w152 (push w208 (push w365 (push w366 (push w367 (push w368 emptyBook))))))
def g370 : Family := [[5,6,7,8],[4,7,13],[4,8,16],[13,14,15,16]]
theorem w370 : Wins g370 := branching (S:=[g9,g359,g264,g30,g208,g209,g210,g211,g50]) (c:=[0,0,0,0,7,260,516,772,1028,0,0,0,0,1284,1540,1796,2052]) (by decide +kernel) (push w9 (push w359 (push w264 (push w30 (push w208 (push w209 (push w210 (push w211 (push w50 emptyBook)))))))))
def g371 : Family := [[5,6,7,8],[15,16]]
theorem w371 : Wins g371 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,15,271,527,783,0,0,0,0,0,0,1040,1039]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g372 : Family := [[5,6,7,8],[14,16]]
theorem w372 : Wins g372 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,14,270,526,782,0,0,0,0,0,1040,0,1038]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g373 : Family := [[5,6,7,8],[9,11],[14,15,16]]
theorem w373 : Wins g373 := branching (S:=[g360,g265,g34,g365,g209,g371,g372,g84]) (c:=[0,0,0,0,0,9,265,521,777,1035,0,1033,0,0,1289,1545,1801]) (by decide +kernel) (push w360 (push w265 (push w34 (push w365 (push w209 (push w371 (push w372 (push w84 emptyBook))))))))
def g374 : Family := [[5,6,7,8],[13,16]]
theorem w374 : Wins g374 := branching (S:=[g82,g80,g33,g83,g48]) (c:=[0,0,0,0,0,13,269,525,781,0,0,0,0,1040,0,0,1037]) (by decide +kernel) (push w82 (push w80 (push w33 (push w83 (push w48 emptyBook)))))
def g375 : Family := [[5,6,7,8],[9,11],[13,15,16]]
theorem w375 : Wins g375 := branching (S:=[g361,g266,g197,g366,g210,g371,g374,g352]) (c:=[0,0,0,0,0,9,265,521,777,1035,0,1033,0,1289,0,1545,1801]) (by decide +kernel) (push w361 (push w266 (push w197 (push w366 (push w210 (push w371 (push w374 (push w352 emptyBook))))))))
def g376 : Family := [[5,6,7,8],[9,11],[13,14,16]]
theorem w376 : Wins g376 := branching (S:=[g362,g267,g198,g367,g211,g372,g374,g354]) (c:=[0,0,0,0,0,9,265,521,777,1035,0,1033,0,1289,1545,0,1801]) (by decide +kernel) (push w362 (push w267 (push w198 (push w367 (push w211 (push w372 (push w374 (push w354 emptyBook))))))))
def g377 : Family := [[5,6,7,8],[9,11],[13,14,15]]
theorem w377 : Wins g377 := branching (S:=[g363,g81,g199,g368,g50,g84,g352,g354]) (c:=[0,0,0,0,0,9,265,521,777,1035,0,1033,0,1289,1545,1801,0]) (by decide +kernel) (push w363 (push w81 (push w199 (push w368 (push w50 (push w84 (push w352 (push w354 emptyBook))))))))
def g378 : Family := [[5,6,7,8],[9,11],[4,7,13],[4,8,16],[13,14,15,16]]
theorem w378 : Wins g378 := branching (S:=[g358,g364,g268,g300,g369,g370,g373,g375,g376,g377]) (c:=[0,0,0,0,7,260,516,772,1028,1291,0,1289,0,1540,1796,2052,2308]) (by decide +kernel) (push w358 (push w364 (push w268 (push w300 (push w369 (push w370 (push w373 (push w375 (push w376 (push w377 emptyBook))))))))))
def g379 : Family := [[2,6],[9,11,12]]
theorem w379 : Wins g379 := branching (S:=[g56,g128,g252,g4]) (c:=[0,0,6,0,0,0,2,0,0,258,0,514,770,0,0,0,0]) (by decide +kernel) (push w56 (push w128 (push w252 (push w4 emptyBook))))
def g380 : Family := [[2,6],[14,15]]
theorem w380 : Wins g380 := branching (S:=[g10,g213]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w213 emptyBook))
def g381 : Family := [[2,6],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w381 : Wins g381 := branching (S:=[g57,g215,g214,g379,g380]) (c:=[0,0,6,0,268,0,2,0,268,268,0,268,528,0,784,784,1036]) (by decide +kernel) (push w57 (push w215 (push w214 (push w379 (push w380 emptyBook)))))
def g382 : Family := [[5,6,7,8],[9,11,12],[8,12,16]]
theorem w382 : Wins g382 := branching (S:=[g56,g83,g48,g4]) (c:=[0,0,0,0,0,8,8,8,268,524,0,524,776,0,0,0,524]) (by decide +kernel) (push w56 (push w83 (push w48 (push w4 emptyBook))))
def g383 : Family := [[5,6,7],[9,11,12]]
theorem w383 : Wins g383 := branching (S:=[g56,g83]) (c:=[0,0,0,0,0,6,5,5,0,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w83 emptyBook))
def g384 : Family := [[5,6,7],[9,11,12],[13,15,16]]
theorem w384 : Wins g384 := branching (S:=[g154,g366,g383]) (c:=[0,0,0,0,0,6,5,5,0,267,0,265,265,527,0,525,525]) (by decide +kernel) (push w154 (push w366 (push w383 emptyBook)))
def g385 : Family := [[5,6,7,8],[4,7,13],[13,15,16]]
theorem w385 : Wins g385 := branching (S:=[g48,g6,g33,g35]) (c:=[0,0,0,0,13,263,263,525,263,0,0,0,0,775,0,13,13]) (by decide +kernel) (push w48 (push w6 (push w33 (push w35 emptyBook))))
def g386 : Family := [[6,7,8],[9,11,12]]
theorem w386 : Wins g386 := branching (S:=[g56,g82]) (c:=[0,0,0,0,0,0,7,6,6,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w82 emptyBook))
def g387 : Family := [[5,6,7,8],[9,11,12]]
theorem w387 : Wins g387 := branching (S:=[g56,g48]) (c:=[0,0,0,0,0,6,5,5,5,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w48 emptyBook))
def g388 : Family := [[5,6,7,8],[9,11,12],[15,16]]
theorem w388 : Wins g388 := branching (S:=[g386,g269,g301,g383,g371,g387]) (c:=[0,0,0,0,0,15,271,527,783,1035,0,1033,1033,0,0,1296,1295]) (by decide +kernel) (push w386 (push w269 (push w301 (push w383 (push w371 (push w387 emptyBook))))))
def g389 : Family := [[5,6,7,8],[4,8,16]]
theorem w389 : Wins g389 := branching (S:=[[],g83]) (c:=[0,0,0,0,8,8,8,8,260,0,0,0,0,0,0,0,8]) (by decide +kernel) (push noGoals (push w83 emptyBook))
def g390 : Family := [[5,6,7,8],[9,11,12],[4,8,12,16]]
theorem w390 : Wins g390 := branching (S:=[g48,g56,g83,g389]) (c:=[0,0,0,0,12,264,264,264,524,12,0,12,777,0,0,0,12]) (by decide +kernel) (push w48 (push w56 (push w83 (push w389 emptyBook))))
def g391 : Family := [[5,6,7,8],[9,11,12],[4,8,12]]
theorem w391 : Wins g391 := branching (S:=[g48,g56,g83,g4]) (c:=[0,0,0,0,12,264,264,264,524,12,0,12,776,0,0,0,0]) (by decide +kernel) (push w48 (push w56 (push w83 (push w4 emptyBook))))
def g392 : Family := [[5,6,7,8],[9,11,12],[4,7,13],[4,8,12,16],[13,15,16]]
theorem w392 : Wins g392 := branching (S:=[g382,g71,g303,g384,g385,g375,g388,g390,g391]) (c:=[0,0,0,0,13,263,263,525,772,1036,0,1036,1284,1540,0,1805,2061]) (by decide +kernel) (push w382 (push w71 (push w303 (push w384 (push w385 (push w375 (push w388 (push w390 (push w391 emptyBook)))))))))
def g393 : Family := [[5,6,7],[9,11,12],[13,14,16]]
theorem w393 : Wins g393 := branching (S:=[g155,g367,g383]) (c:=[0,0,0,0,0,6,5,5,0,267,0,265,265,526,525,0,525]) (by decide +kernel) (push w155 (push w367 (push w383 emptyBook)))
def g394 : Family := [[5,6,7,8],[4,7,13],[13,14,16]]
theorem w394 : Wins g394 := branching (S:=[g48,g7,g33,g37]) (c:=[0,0,0,0,13,263,263,525,263,0,0,0,0,775,13,0,13]) (by decide +kernel) (push w48 (push w7 (push w33 (push w37 emptyBook))))
def g395 : Family := [[5,6,7,8],[9,11,12],[14,16]]
theorem w395 : Wins g395 := branching (S:=[g386,g269,g301,g383,g372,g387]) (c:=[0,0,0,0,0,14,270,526,782,1035,0,1033,1033,0,1296,0,1294]) (by decide +kernel) (push w386 (push w269 (push w301 (push w383 (push w372 (push w387 emptyBook))))))
def g396 : Family := [[5,6,7,8],[9,11,12],[4,7,13],[4,8,12,16],[13,14,16]]
theorem w396 : Wins g396 := branching (S:=[g382,g75,g303,g393,g394,g376,g395,g390,g391]) (c:=[0,0,0,0,13,263,263,525,772,1036,0,1036,1284,1540,1805,0,2061]) (by decide +kernel) (push w382 (push w75 (push w303 (push w393 (push w394 (push w376 (push w395 (push w390 (push w391 emptyBook)))))))))
def g397 : Family := [[5,7,8],[4,7,13],[13,14,15]]
theorem w397 : Wins g397 := branching (S:=[g0,g262,g10,g80]) (c:=[0,0,0,0,7,7,0,269,7,0,0,0,0,519,781,781,0]) (by decide +kernel) (push w0 (push w262 (push w10 (push w80 emptyBook))))
def g398 : Family := [[4,7]]
theorem w398 : Wins g398 := branching (S:=[[]]) (c:=[0,0,0,0,7,0,0,4,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g399 : Family := [[4,7],[14,15]]
theorem w399 : Wins g399 := branching (S:=[g10,g398]) (c:=[0,0,0,0,7,0,0,4,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w398 emptyBook))
end StripBook.Higher.Jagged.Sharp
