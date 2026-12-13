import X05
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g1200 : Family := [[2,7],[3,7,11,15],[13,15]]
theorem w1200 : Wins g1200 := branching (S:=[g12,g909,g680,g1198]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,0,527,0,781,0]) (by decide +kernel) (push w12 (push w909 (push w680 (push w1198 emptyBook))))
def g1201 : Family := [[5,9],[9,10,11],[13,14]]
theorem w1201 : Wins g1201 := branching (S:=[g14,g1083,g455]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,0,526,525,0,0]) (by decide +kernel) (push w14 (push w1083 (push w455 emptyBook)))
def g1202 : Family := [[5,9],[2,7],[9,10,11],[3,7,11,15],[13,14,15]]
theorem w1202 : Wins g1202 := branching (S:=[g1144,g1173,g1197,g1084,g1080,g1199,g1200,g1201]) (c:=[0,0,7,7,0,265,0,514,0,773,265,1033,0,1289,1545,1799,0]) (by decide +kernel) (push w1144 (push w1173 (push w1197 (push w1084 (push w1080 (push w1199 (push w1200 (push w1201 emptyBook))))))))
def g1203 : Family := [[5,9],[2,7,12],[9,10,11,12],[3,7,11]]
theorem w1203 : Wins g1203 := branching (S:=[g450,g959,g922,g1087,g454,g455]) (c:=[0,0,7,7,0,265,0,521,0,773,265,1031,1287,0,0,0,0]) (by decide +kernel) (push w450 (push w959 (push w922 (push w1087 (push w454 (push w455 emptyBook))))))
def g1204 : Family := [[5,9],[2,7,12],[9,10,11,12],[3,7,11,15],[14,15]]
theorem w1204 : Wins g1204 := branching (S:=[g1146,g1154,g960,g1153,g1088,g1104,g1199,g1203]) (c:=[0,0,7,271,0,521,0,783,0,1029,521,1289,1545,0,271,1806,0]) (by decide +kernel) (push w1146 (push w1154 (push w960 (push w1153 (push w1088 (push w1104 (push w1199 (push w1203 emptyBook))))))))
def g1205 : Family := [[3,7,15],[13,15]]
theorem w1205 : Wins g1205 := branching (S:=[[],g1085]) (c:=[0,0,0,15,0,0,0,15,0,0,0,0,0,15,0,269,0]) (by decide +kernel) (push noGoals (push w1085 emptyBook))
def g1206 : Family := [[2,7,12],[10,11,12],[3,7,11,15],[13,15]]
theorem w1206 : Wins g1206 := branching (S:=[g1141,g1011,g909,g1205,g1082,g1087]) (c:=[0,0,12,271,0,0,0,524,0,0,12,780,1031,271,0,1293,0]) (by decide +kernel) (push w1141 (push w1011 (push w909 (push w1205 (push w1082 (push w1087 emptyBook))))))
def g1207 : Family := [[2,7,12],[3,7,15],[13,15]]
theorem w1207 : Wins g1207 := branching (S:=[g12,g191,g137,g1103]) (c:=[0,0,7,271,0,0,0,527,0,0,0,0,7,271,0,781,0]) (by decide +kernel) (push w12 (push w191 (push w137 (push w1103 emptyBook))))
def g1208 : Family := [[5,9],[2,7,12],[9,10,11,12],[3,7,11,15],[13,15]]
theorem w1208 : Wins g1208 := branching (S:=[g1148,g1154,g961,g1153,g1206,g1207,g1200,g1203]) (c:=[0,0,7,271,0,521,0,783,0,1029,521,1289,1545,271,0,1805,0]) (by decide +kernel) (push w1148 (push w1154 (push w961 (push w1153 (push w1206 (push w1207 (push w1200 (push w1203 emptyBook))))))))
def g1209 : Family := [[2,12],[3,11],[13,14]]
theorem w1209 : Wins g1209 := branching (S:=[g876,g942,g922]) (c:=[0,0,12,267,0,0,0,0,0,0,0,259,2,526,525,0,0]) (by decide +kernel) (push w876 (push w942 (push w922 emptyBook)))
def g1210 : Family := [[10,12],[13,14]]
theorem w1210 : Wins g1210 := branching (S:=[g14,g451]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,270,269,0,0]) (by decide +kernel) (push w14 (push w451 emptyBook))
def g1211 : Family := [[2,7,12],[10,11,12],[3,7,11],[13,14]]
theorem w1211 : Wins g1211 := branching (S:=[g1019,g942,g1186,g1210,g1083,g1087]) (c:=[0,0,7,7,0,0,0,267,0,0,523,775,1031,1294,1293,0,0]) (by decide +kernel) (push w1019 (push w942 (push w1186 (push w1210 (push w1083 (push w1087 emptyBook))))))
def g1212 : Family := [[5,9],[9,10,12],[13,14]]
theorem w1212 : Wins g1212 := branching (S:=[g14,g1210,g454]) (c:=[0,0,0,0,0,9,0,0,0,261,9,0,9,526,525,0,0]) (by decide +kernel) (push w14 (push w1210 (push w454 emptyBook)))
def g1213 : Family := [[5,9],[2,7,12],[9,10,11,12],[3,7,11],[13,14]]
theorem w1213 : Wins g1213 := branching (S:=[g1149,g1174,g1209,g1211,g1212,g1201,g1203]) (c:=[0,0,7,7,0,265,0,521,0,773,265,1031,1287,1550,1549,0,0]) (by decide +kernel) (push w1149 (push w1174 (push w1209 (push w1211 (push w1212 (push w1201 (push w1203 emptyBook)))))))
def g1214 : Family := [[2,3,4],[5,9],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12],[13,14,15]]
theorem w1214 : Wins g1214 := branching (S:=[g1150,g1155,g1166,g1175,g1183,g1185,g1093,g1188,g1196,g1202,g1204,g1208,g1213]) (c:=[0,0,4,260,524,777,0,1036,1284,1541,1796,2060,2308,2564,2820,3076,0]) (by decide +kernel) (push w1150 (push w1155 (push w1166 (push w1175 (push w1183 (push w1185 (push w1093 (push w1188 (push w1196 (push w1202 (push w1204 (push w1208 (push w1213 emptyBook)))))))))))))
def g1215 : Family := [[2,3,4],[5,6,7,8],[5,9],[3,6,9],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w1215 : Wins g1215 := branching (S:=[g554,g640,g725,g776,g825,g948,g963,g1094,g1095,g1109,g1116,g1123,g1130,g1135,g1214]) (c:=[0,0,3,265,515,777,1033,1289,1545,1797,2057,2313,2569,2825,3081,3337,3590]) (by decide +kernel) (push w554 (push w640 (push w725 (push w776 (push w825 (push w948 (push w963 (push w1094 (push w1095 (push w1109 (push w1116 (push w1123 (push w1130 (push w1135 (push w1214 emptyBook)))))))))))))))
def g1216 : Family := [[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1216 : Wins g1216 := branching (S:=[g3,g165,g89,g0]) (c:=[0,0,0,0,0,0,0,0,0,12,12,12,272,528,528,528,780]) (by decide +kernel) (push w3 (push w165 (push w89 (push w0 emptyBook))))
def g1217 : Family := [[0,8],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1217 : Wins g1217 := branching (S:=[g90,g1216,g95,g96,g97,g98,g99,g100,g101,g102]) (c:=[8,0,0,0,0,0,0,0,256,520,776,1032,1288,1544,1800,2056,2312]) (by decide +kernel) (push w90 (push w1216 (push w95 (push w96 (push w97 (push w98 (push w99 (push w100 (push w101 (push w102 emptyBook))))))))))
def g1218 : Family := [[0,8]]
theorem w1218 : Wins g1218 := branching (S:=[[]]) (c:=[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1219 : Family := [[0,8],[11,15]]
theorem w1219 : Wins g1219 := branching (S:=[g91,g1218]) (c:=[8,0,0,0,0,0,0,0,0,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w1218 emptyBook))
def g1220 : Family := [[0,8],[4,10,13]]
theorem w1220 : Wins g1220 := branching (S:=[g92,g117,g121,g93]) (c:=[8,0,0,0,256,0,0,0,0,0,512,0,0,768,0,0,0]) (by decide +kernel) (push w92 (push w117 (push w121 (push w93 emptyBook))))
def g1221 : Family := [[0,8],[4,10]]
theorem w1221 : Wins g1221 := branching (S:=[g93,g1218]) (c:=[8,0,0,0,266,0,0,0,0,0,260,0,0,0,0,0,0]) (by decide +kernel) (push w93 (push w1218 emptyBook))
def g1222 : Family := [[4,10],[14,16]]
theorem w1222 : Wins g1222 := branching (S:=[g37,g93]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w93 emptyBook))
def g1223 : Family := [[0,8],[4,10,13],[13,14,16]]
theorem w1223 : Wins g1223 := branching (S:=[g38,g1218,g1222]) (c:=[8,0,0,0,269,0,0,0,0,0,269,0,0,512,269,0,269]) (by decide +kernel) (push w38 (push w1218 (push w1222 emptyBook)))
def g1224 : Family := [[0,8],[4,10,13],[11,15],[13,14,15,16]]
theorem w1224 : Wins g1224 := branching (S:=[g94,g1219,g1220,g1221,g1223]) (c:=[8,0,0,0,269,0,0,0,0,0,269,527,0,783,527,1035,527]) (by decide +kernel) (push w94 (push w1219 (push w1220 (push w1221 (push w1223 emptyBook)))))
def g1225 : Family := [[9,10]]
theorem w1225 : Wins g1225 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,10,9,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1226 : Family := [[9,10,12],[4,12,16],[13,14,15,16]]
theorem w1226 : Wins g1226 := branching (S:=[g3,g1225,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,12,12,0,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w1225 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1227 : Family := [[9,10,11],[4,16],[13,14,15,16]]
theorem w1227 : Wins g1227 := branching (S:=[g165,g452,g4,g1225,g169]) (c:=[0,0,0,0,16,0,0,0,0,272,528,784,0,16,16,16,1028]) (by decide +kernel) (push w165 (push w452 (push w4 (push w1225 (push w169 emptyBook)))))
def g1228 : Family := [[9,10,11,12],[4,12,16],[14,15,16]]
theorem w1228 : Wins g1228 := branching (S:=[g89,g5,g165,g10]) (c:=[0,0,0,0,16,0,0,0,0,268,268,268,528,0,16,16,780]) (by decide +kernel) (push w89 (push w5 (push w165 (push w10 emptyBook))))
def g1229 : Family := [[9,10,11,12],[4,12,16],[13,15,16]]
theorem w1229 : Wins g1229 := branching (S:=[g89,g6,g165,g12]) (c:=[0,0,0,0,16,0,0,0,0,268,268,268,528,16,0,16,780]) (by decide +kernel) (push w89 (push w6 (push w165 (push w12 emptyBook))))
def g1230 : Family := [[9,10,11,12],[4,12,16],[13,14,16]]
theorem w1230 : Wins g1230 := branching (S:=[g89,g7,g165,g14]) (c:=[0,0,0,0,16,0,0,0,0,268,268,268,528,16,16,0,780]) (by decide +kernel) (push w89 (push w7 (push w165 (push w14 emptyBook))))
def g1231 : Family := [[7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[4,12,16],[13,14,15,16]]
theorem w1231 : Wins g1231 := branching (S:=[g967,g94,g110,g41,g1226,g1227,g1228,g1229,g1230,g115]) (c:=[0,0,0,0,12,0,0,268,0,524,775,1031,1287,1543,1799,2055,2316]) (by decide +kernel) (push w967 (push w94 (push w110 (push w41 (push w1226 (push w1227 (push w1228 (push w1229 (push w1230 (push w115 emptyBook))))))))))
def g1232 : Family := [[10,11,12],[4,12,16],[13,14,15,16]]
theorem w1232 : Wins g1232 := branching (S:=[g3,g452,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,0,12,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w452 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1233 : Family := [[0,8],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1233 : Wins g1233 := branching (S:=[g95,g1232,g140,g141,g142,g144,g145,g146,g147]) (c:=[8,0,0,0,8,0,0,0,256,0,520,776,1032,1288,1544,1800,2056]) (by decide +kernel) (push w95 (push w1232 (push w140 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook)))))))))
def g1234 : Family := [[0,8],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1234 : Wins g1234 := branching (S:=[g96,g41,g140,g151,g152,g153,g154,g155,g156]) (c:=[8,0,0,0,8,0,0,0,256,520,0,776,1032,1288,1544,1800,2056]) (by decide +kernel) (push w96 (push w41 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook)))))))))
def g1235 : Family := [[0,8],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1235 : Wins g1235 := branching (S:=[g97,g1226,g141,g151,g274,g160,g161,g162,g163]) (c:=[8,0,0,0,8,0,0,0,256,520,776,0,1032,1288,1544,1800,2056]) (by decide +kernel) (push w97 (push w1226 (push w141 (push w151 (push w274 (push w160 (push w161 (push w162 (push w163 emptyBook)))))))))
def g1236 : Family := [[0,8],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1236 : Wins g1236 := branching (S:=[g98,g1227,g142,g152,g274,g166,g167,g168,g169]) (c:=[8,0,0,0,8,0,0,0,256,520,776,1032,0,1288,1544,1800,2056]) (by decide +kernel) (push w98 (push w1227 (push w142 (push w152 (push w274 (push w166 (push w167 (push w168 (push w169 emptyBook)))))))))
def g1237 : Family := [[0,8],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1237 : Wins g1237 := branching (S:=[g99,g1228,g144,g153,g160,g166,g171,g172,g173]) (c:=[8,0,0,0,8,0,0,0,256,520,776,1032,1288,0,1544,1800,2056]) (by decide +kernel) (push w99 (push w1228 (push w144 (push w153 (push w160 (push w166 (push w171 (push w172 (push w173 emptyBook)))))))))
def g1238 : Family := [[9,10,11,12],[13,15]]
theorem w1238 : Wins g1238 := branching (S:=[g143,g56,g159,g165,g89]) (c:=[0,0,0,0,0,0,0,0,0,13,269,525,781,1039,0,1037,0]) (by decide +kernel) (push w143 (push w56 (push w159 (push w165 (push w89 emptyBook)))))
def g1239 : Family := [[0,8],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1239 : Wins g1239 := branching (S:=[g100,g1229,g145,g154,g161,g167,g171,g177,g1238]) (c:=[8,0,0,0,8,0,0,0,256,520,776,1032,1288,1544,0,1800,2056]) (by decide +kernel) (push w100 (push w1229 (push w145 (push w154 (push w161 (push w167 (push w171 (push w177 (push w1238 emptyBook)))))))))
def g1240 : Family := [[0,8],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1240 : Wins g1240 := branching (S:=[g101,g1230,g146,g155,g162,g168,g172,g177,g180]) (c:=[8,0,0,0,8,0,0,0,256,520,776,1032,1288,1544,1800,0,2056]) (by decide +kernel) (push w101 (push w1230 (push w146 (push w155 (push w162 (push w168 (push w172 (push w177 (push w180 emptyBook)))))))))
def g1241 : Family := [[9,10,11,12],[4,12],[13,14,15]]
theorem w1241 : Wins g1241 := branching (S:=[g0,g169,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,0,12,12,12,260,524,780,1036,0]) (by decide +kernel) (push w0 (push w169 (push w10 (push w12 (push w14 emptyBook)))))
def g1242 : Family := [[0,8],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1242 : Wins g1242 := branching (S:=[g102,g1241,g147,g156,g163,g169,g173,g1238,g180]) (c:=[8,0,0,0,8,0,0,0,256,520,776,1032,1288,1544,1800,2056,0]) (by decide +kernel) (push w102 (push w1241 (push w147 (push w156 (push w163 (push w169 (push w173 (push w1238 (push w180 emptyBook)))))))))
def g1243 : Family := [[0,8],[7,12],[9,10,11,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1243 : Wins g1243 := branching (S:=[g103,g1217,g1224,g1231,g1233,g1234,g1235,g1236,g1237,g1239,g1240,g1242]) (c:=[8,0,0,0,263,0,0,524,768,1031,1287,1543,1799,2055,2311,2567,2823]) (by decide +kernel) (push w103 (push w1217 (push w1224 (push w1231 (push w1233 (push w1234 (push w1235 (push w1236 (push w1237 (push w1239 (push w1240 (push w1242 emptyBook))))))))))))
def g1244 : Family := [[10,11,12],[8,12,16],[13,14,15,16]]
theorem w1244 : Wins g1244 := branching (S:=[g3,g452,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,12,0,12,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w452 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1245 : Family := [[6,9],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1245 : Wins g1245 := branching (S:=[g1,g2,g1244,g9,g11,g13,g15,g16]) (c:=[0,0,0,0,0,0,9,0,265,518,9,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w1 (push w2 (push w1244 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1246 : Family := [[3,9],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1246 : Wins g1246 := branching (S:=[g1,g2,g1244,g9,g11,g13,g15,g16]) (c:=[0,0,0,9,0,0,0,0,265,515,9,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w1 (push w2 (push w1244 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1247 : Family := [[3,6],[13,14,15,16]]
theorem w1247 : Wins g1247 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,259,515,771,1027]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1248 : Family := [[3,6,9],[13,14,15,16]]
theorem w1248 : Wins g1248 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,259,515,771,1027]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1249 : Family := [[3,6,9],[9,10,11]]
theorem w1249 : Wins g1249 := branching (S:=[[],g452]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g1250 : Family := [[3,6,9],[9,10,11,12]]
theorem w1250 : Wins g1250 := branching (S:=[[],g143]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w143 emptyBook))
def g1251 : Family := [[3,6,9]]
theorem w1251 : Wins g1251 := branching (S:=[[]]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1252 : Family := [[3,6,9],[13,14,15]]
theorem w1252 : Wins g1252 := branching (S:=[g0,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1251 emptyBook))
def g1253 : Family := [[3,6,9],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1253 : Wins g1253 := branching (S:=[g2,g1247,g1248,g1249,g1250,g1252]) (c:=[0,0,0,9,0,0,9,0,0,268,524,524,784,1040,1040,1040,1292]) (by decide +kernel) (push w2 (push w1247 (push w1248 (push w1249 (push w1250 (push w1252 emptyBook))))))
def g1254 : Family := [[0,6,10],[13,14,15,16]]
theorem w1254 : Wins g1254 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1255 : Family := [[0,6],[13,14,15,16]]
theorem w1255 : Wins g1255 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1256 : Family := [[0,6,10]]
theorem w1256 : Wins g1256 := branching (S:=[[]]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1257 : Family := [[0,6,10],[13,14,15]]
theorem w1257 : Wins g1257 := branching (S:=[g0,g1256]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1256 emptyBook))
def g1258 : Family := [[0,6,10],[10,11,12],[8,12,16],[13,14,15,16]]
theorem w1258 : Wins g1258 := branching (S:=[g1,g1254,g1255,g9,g11,g13,g15,g1257]) (c:=[10,0,0,0,0,0,10,0,268,0,524,10,778,1034,1290,1546,1804]) (by decide +kernel) (push w1 (push w1254 (push w1255 (push w9 (push w11 (push w13 (push w15 (push w1257 emptyBook))))))))
def g1259 : Family := [[3,6,9],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w1259 : Wins g1259 := branching (S:=[g1,g1248,g1247,g9,g11,g13,g15,g1252]) (c:=[0,0,0,9,0,0,9,0,268,524,0,9,777,1033,1289,1545,1804]) (by decide +kernel) (push w1 (push w1248 (push w1247 (push w9 (push w11 (push w13 (push w15 (push w1252 emptyBook))))))))
def g1260 : Family := [[3,6,9],[9,10,12],[8,12,16],[13,14,15,16]]
theorem w1260 : Wins g1260 := branching (S:=[g1,g1248,g1247,g9,g11,g13,g15,g1252]) (c:=[0,0,0,9,0,0,9,0,268,524,9,0,777,1033,1289,1545,1804]) (by decide +kernel) (push w1 (push w1248 (push w1247 (push w9 (push w11 (push w13 (push w15 (push w1252 emptyBook))))))))
def g1261 : Family := [[0,10],[13,14,15,16]]
theorem w1261 : Wins g1261 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[10,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1262 : Family := [[3,6,9],[0,6,10],[9,10,11],[13,14,15,16]]
theorem w1262 : Wins g1262 := branching (S:=[g98,g1261,g142,g152,g1254,g166,g167,g168,g169]) (c:=[6,0,0,6,0,0,265,0,0,518,774,1033,0,1286,1542,1798,2054]) (by decide +kernel) (push w98 (push w1261 (push w142 (push w152 (push w1254 (push w166 (push w167 (push w168 (push w169 emptyBook)))))))))
def g1263 : Family := [[3,6],[14,15,16]]
theorem w1263 : Wins g1263 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,0,259,515,771]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1264 : Family := [[3,6,9],[14,15]]
theorem w1264 : Wins g1264 := branching (S:=[g10,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1251 emptyBook))
def g1265 : Family := [[3,6,9],[9,10,11,12],[8,12,16],[14,15,16]]
theorem w1265 : Wins g1265 := branching (S:=[g11,g1250,g1263,g1249,g1264]) (c:=[0,0,0,9,0,0,9,0,272,524,9,9,784,0,272,272,1036]) (by decide +kernel) (push w11 (push w1250 (push w1263 (push w1249 (push w1264 emptyBook)))))
def g1266 : Family := [[3,6],[13,15,16]]
theorem w1266 : Wins g1266 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,259,0,515,771]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1267 : Family := [[3,6,9],[13,15]]
theorem w1267 : Wins g1267 := branching (S:=[g12,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1251 emptyBook))
def g1268 : Family := [[3,6,9],[9,10,11,12],[8,12,16],[13,15,16]]
theorem w1268 : Wins g1268 := branching (S:=[g13,g1250,g1266,g1249,g1267]) (c:=[0,0,0,9,0,0,9,0,272,524,9,9,784,272,0,272,1036]) (by decide +kernel) (push w13 (push w1250 (push w1266 (push w1249 (push w1267 emptyBook)))))
def g1269 : Family := [[3,6],[13,14,16]]
theorem w1269 : Wins g1269 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,259,515,0,771]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1270 : Family := [[3,6,9],[13,14]]
theorem w1270 : Wins g1270 := branching (S:=[g14,g1251]) (c:=[0,0,0,6,0,0,3,0,0,3,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1251 emptyBook))
def g1271 : Family := [[3,6,9],[9,10,11,12],[8,12,16],[13,14,16]]
theorem w1271 : Wins g1271 := branching (S:=[g15,g1250,g1269,g1249,g1270]) (c:=[0,0,0,9,0,0,9,0,272,524,9,9,784,272,272,0,1036]) (by decide +kernel) (push w15 (push w1250 (push w1269 (push w1249 (push w1270 emptyBook)))))
def g1272 : Family := [[0,10],[13,14,15]]
theorem w1272 : Wins g1272 := branching (S:=[g0,g10,g12,g14]) (c:=[10,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1273 : Family := [[3,6,9],[0,6,10],[9,10,11,12],[13,14,15]]
theorem w1273 : Wins g1273 := branching (S:=[g102,g1272,g147,g156,g163,g169,g173,g1238,g180]) (c:=[6,0,0,6,0,0,265,0,0,518,774,1030,1286,1542,1798,2054,0]) (by decide +kernel) (push w102 (push w1272 (push w147 (push w156 (push w163 (push w169 (push w173 (push w1238 (push w180 emptyBook)))))))))
def g1274 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1274 : Wins g1274 := branching (S:=[g17,g1245,g1246,g1253,g1258,g1259,g1260,g1262,g1265,g1268,g1271,g1273]) (c:=[3,0,0,256,0,0,512,0,768,1027,1280,1536,1800,2048,2304,2560,2824]) (by decide +kernel) (push w17 (push w1245 (push w1246 (push w1253 (push w1258 (push w1259 (push w1260 (push w1262 (push w1265 (push w1268 (push w1271 (push w1273 emptyBook))))))))))))
def g1275 : Family := [[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1275 : Wins g1275 := branching (S:=[g3,g20,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,266,524,780,1036,1292]) (by decide +kernel) (push w3 (push w20 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1276 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1276 : Wins g1276 := branching (S:=[g1,g18,g19,g1275,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,1289,1545,1801,2057]) (by decide +kernel) (push w1 (push w18 (push w19 (push w1275 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1277 : Family := [[3,6,9],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1277 : Wins g1277 := branching (S:=[g1,g1248,g1247,g1249,g1250,g1252]) (c:=[0,0,0,9,0,0,9,0,268,524,9,9,784,1040,1040,1040,1292]) (by decide +kernel) (push w1 (push w1248 (push w1247 (push w1249 (push w1250 (push w1252 emptyBook))))))
def g1278 : Family := [[3,9],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1278 : Wins g1278 := branching (S:=[g18,g1,g19,g1275,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1275 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1279 : Family := [[3,6,9],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1279 : Wins g1279 := branching (S:=[g19,g1248,g1247,g1249,g1250,g1252]) (c:=[0,0,0,9,268,0,9,0,0,524,9,9,784,1040,1040,1040,1292]) (by decide +kernel) (push w19 (push w1248 (push w1247 (push w1249 (push w1250 (push w1252 emptyBook))))))
def g1280 : Family := [[0,6,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1280 : Wins g1280 := branching (S:=[g18,g1,g19,g1255,g20,g23,g24,g25,g26]) (c:=[10,0,0,0,266,0,10,0,522,0,780,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1255 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1281 : Family := [[3,6,9],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1281 : Wins g1281 := branching (S:=[g18,g1,g19,g1247,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,9,0,521,780,0,9,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1247 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1282 : Family := [[3,6,9],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1282 : Wins g1282 := branching (S:=[g18,g1,g19,g1247,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,9,0,521,780,9,0,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1247 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1283 : Family := [[10,11],[4,8,16],[13,14,15,16]]
theorem w1283 : Wins g1283 := branching (S:=[g452,g20,g419]) (c:=[0,0,0,0,16,0,0,0,16,0,267,266,0,16,16,16,516]) (by decide +kernel) (push w452 (push w20 (push w419 emptyBook)))
def g1284 : Family := [[3,6,9],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1284 : Wins g1284 := branching (S:=[g20,g1249,g1283,g62,g63,g64,g65]) (c:=[0,0,0,9,272,0,9,0,272,515,9,9,0,777,1033,1289,1545]) (by decide +kernel) (push w20 (push w1249 (push w1283 (push w62 (push w63 (push w64 (push w65 emptyBook)))))))
def g1285 : Family := [[10,11,12],[4,8,12,16],[14,15,16]]
theorem w1285 : Wins g1285 := branching (S:=[g5,g452,g143,g10]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,272,0,528,528,780]) (by decide +kernel) (push w5 (push w452 (push w143 (push w10 emptyBook))))
def g1286 : Family := [[3,6]]
theorem w1286 : Wins g1286 := branching (S:=[[]]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1287 : Family := [[3,6,9],[9,10,11,12],[4,8,12]]
theorem w1287 : Wins g1287 := branching (S:=[g22,g1251,g1286,g240]) (c:=[0,0,0,9,268,0,9,0,268,524,9,9,777,0,0,0,0]) (by decide +kernel) (push w22 (push w1251 (push w1286 (push w240 emptyBook))))
def g1288 : Family := [[3,6,9],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1288 : Wins g1288 := branching (S:=[g23,g1250,g1285,g62,g1287]) (c:=[0,0,0,9,272,0,9,0,272,515,9,9,777,0,272,272,1038]) (by decide +kernel) (push w23 (push w1250 (push w1285 (push w62 (push w1287 emptyBook)))))
def g1289 : Family := [[10,11,12],[4,8,12,16],[13,15,16]]
theorem w1289 : Wins g1289 := branching (S:=[g6,g452,g143,g12]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,272,528,0,528,780]) (by decide +kernel) (push w6 (push w452 (push w143 (push w12 emptyBook))))
def g1290 : Family := [[3,6,9],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1290 : Wins g1290 := branching (S:=[g24,g1250,g1289,g63,g1287]) (c:=[0,0,0,9,272,0,9,0,272,515,9,9,777,272,0,272,1037]) (by decide +kernel) (push w24 (push w1250 (push w1289 (push w63 (push w1287 emptyBook)))))
def g1291 : Family := [[10,11,12],[4,8,12,16],[13,14,16]]
theorem w1291 : Wins g1291 := branching (S:=[g7,g452,g143,g14]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,272,528,528,0,780]) (by decide +kernel) (push w7 (push w452 (push w143 (push w14 emptyBook))))
def g1292 : Family := [[3,6,9],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1292 : Wins g1292 := branching (S:=[g25,g1250,g1291,g64,g1287]) (c:=[0,0,0,9,272,0,9,0,272,515,9,9,777,272,272,0,1037]) (by decide +kernel) (push w25 (push w1250 (push w1291 (push w64 (push w1287 emptyBook)))))
def g1293 : Family := [[3,6],[13,14,15]]
theorem w1293 : Wins g1293 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,259,515,771,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1294 : Family := [[3,6,9],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1294 : Wins g1294 := branching (S:=[g26,g1252,g1293,g65,g1287]) (c:=[0,0,0,9,268,0,9,0,268,524,9,9,777,1038,1037,1037,0]) (by decide +kernel) (push w26 (push w1252 (push w1293 (push w65 (push w1287 emptyBook)))))
def g1295 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1295 : Wins g1295 := branching (S:=[g27,g1276,g1277,g1278,g1279,g1280,g1281,g1282,g1284,g1288,g1290,g1292,g1294]) (c:=[3,0,0,256,512,0,768,0,1024,1283,1536,1792,2048,2304,2560,2816,3072]) (by decide +kernel) (push w27 (push w1276 (push w1277 (push w1278 (push w1279 (push w1280 (push w1281 (push w1282 (push w1284 (push w1288 (push w1290 (push w1292 (push w1294 emptyBook)))))))))))))
def g1296 : Family := [[0,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1296 : Wins g1296 := branching (S:=[g1,g2,g8,g9,g11,g13,g15,g16]) (c:=[10,0,0,0,0,0,0,0,266,10,512,10,778,1034,1290,1546,1802]) (by decide +kernel) (push w1 (push w2 (push w8 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1297 : Family := [[0,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1297 : Wins g1297 := branching (S:=[g18,g1,g19,g21,g20,g23,g24,g25,g26]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w21 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1298 : Family := [[0,10],[4,10,13],[13,14,15,16]]
theorem w1298 : Wins g1298 := branching (S:=[g3,g32,g5,g6,g7,g0]) (c:=[10,0,0,0,10,0,0,0,0,0,256,0,0,522,778,1034,1290]) (by decide +kernel) (push w3 (push w32 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1299 : Family := [[5,8],[4,13],[13,14,15,16]]
theorem w1299 : Wins g1299 := branching (S:=[g262,g32,g596]) (c:=[0,0,0,0,13,264,0,0,261,0,0,0,0,516,13,13,13]) (by decide +kernel) (push w262 (push w32 (push w596 emptyBook)))
def g1300 : Family := [[5,8],[0,10],[4,10,13],[13,14,15,16]]
theorem w1300 : Wins g1300 := branching (S:=[g28,g1298,g1299,g596,g321,g325,g327]) (c:=[10,0,0,0,10,264,0,0,261,0,512,0,0,778,1034,1290,1546]) (by decide +kernel) (push w28 (push w1298 (push w1299 (push w596 (push w321 (push w325 (push w327 emptyBook)))))))
def g1301 : Family := [[0,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1301 : Wins g1301 := branching (S:=[g19,g2,g41,g42,g43,g44,g45,g46]) (c:=[10,0,0,0,266,0,0,0,0,10,512,10,778,1034,1290,1546,1802]) (by decide +kernel) (push w19 (push w2 (push w41 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1302 : Family := [[11,12],[4,8,12,16],[13,14,15,16]]
theorem w1302 : Wins g1302 := branching (S:=[g3,g20,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,12,0,0,12,267,524,780,1036,1292]) (by decide +kernel) (push w3 (push w20 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1303 : Family := [[0,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1303 : Wins g1303 := branching (S:=[g18,g1,g19,g1302,g20,g23,g24,g25,g26]) (c:=[10,0,0,0,266,0,0,0,522,0,768,10,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1302 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1304 : Family := [[9,11,12],[4,8,12],[13,14,15]]
theorem w1304 : Wins g1304 := branching (S:=[g0,g54,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,12,12,0,12,260,524,780,1036,0]) (by decide +kernel) (push w0 (push w54 (push w10 (push w12 (push w14 emptyBook)))))
def g1305 : Family := [[5,7,8],[7,12],[9,11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w1305 : Wins g1305 := branching (S:=[g8,g21,g1299,g41,g263,g55,g57,g71,g75,g1304]) (c:=[0,0,0,0,7,263,0,524,775,1036,0,1036,1287,1543,1799,2055,2311]) (by decide +kernel) (push w8 (push w21 (push w1299 (push w41 (push w263 (push w55 (push w57 (push w71 (push w75 (push w1304 emptyBook))))))))))
def g1306 : Family := [[9,12],[4,8,12,16],[13,14,15,16]]
theorem w1306 : Wins g1306 := branching (S:=[g3,g20,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,12,12,0,0,265,524,780,1036,1292]) (by decide +kernel) (push w3 (push w20 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1307 : Family := [[0,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1307 : Wins g1307 := branching (S:=[g18,g1,g19,g1306,g20,g23,g24,g25,g26]) (c:=[10,0,0,0,266,0,0,0,522,10,768,0,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1306 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1308 : Family := [[0,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1308 : Wins g1308 := branching (S:=[g20,g9,g42,g55,g62,g63,g64,g65]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w55 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1309 : Family := [[0,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1309 : Wins g1309 := branching (S:=[g23,g11,g43,g57,g62,g67,g68,g69]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,1034,0,1290,1546,1802]) (by decide +kernel) (push w23 (push w11 (push w43 (push w57 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g1310 : Family := [[0,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1310 : Wins g1310 := branching (S:=[g24,g13,g44,g71,g63,g67,g72,g73]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,1034,1290,0,1546,1802]) (by decide +kernel) (push w24 (push w13 (push w44 (push w71 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g1311 : Family := [[0,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1311 : Wins g1311 := branching (S:=[g25,g15,g45,g75,g64,g68,g72,g76]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,1034,1290,1546,0,1802]) (by decide +kernel) (push w25 (push w15 (push w45 (push w75 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g1312 : Family := [[0,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1312 : Wins g1312 := branching (S:=[g26,g16,g46,g1304,g65,g69,g73,g76]) (c:=[10,0,0,0,266,0,0,0,522,10,768,10,1034,1290,1546,1802,0]) (by decide +kernel) (push w26 (push w16 (push w46 (push w1304 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g1313 : Family := [[5,7,8],[0,10],[7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w1313 : Wins g1313 := branching (S:=[g29,g1296,g1297,g1300,g1301,g1303,g1305,g1307,g1308,g1309,g1310,g1311,g1312]) (c:=[10,0,0,0,263,519,0,780,1031,1287,1536,1799,2055,2311,2567,2823,3079]) (by decide +kernel) (push w29 (push w1296 (push w1297 (push w1300 (push w1301 (push w1303 (push w1305 (push w1307 (push w1308 (push w1309 (push w1310 (push w1311 (push w1312 emptyBook)))))))))))))
def g1314 : Family := [[5,6,8],[0,6]]
theorem w1314 : Wins g1314 := branching (S:=[[],g262]) (c:=[6,0,0,0,0,6,256,0,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g1315 : Family := [[5,6,8],[0,6,10],[10,13],[13,14,15,16]]
theorem w1315 : Wins g1315 := branching (S:=[g30,g202,g28,g1314,g34,g197,g198,g199]) (c:=[10,0,0,0,0,262,522,0,262,0,781,0,0,1034,1290,1546,1802]) (by decide +kernel) (push w30 (push w202 (push w28 (push w1314 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g1316 : Family := [[0,3,8],[3,11,15]]
theorem w1316 : Wins g1316 := branching (S:=[[],g91]) (c:=[3,0,0,256,0,0,0,0,3,0,0,3,0,0,0,3,0]) (by decide +kernel) (push noGoals (push w91 emptyBook))
def g1317 : Family := [[0,3,8],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w1317 : Wins g1317 := branching (S:=[g31,g1220,g1316,g138,g36,g38,g39]) (c:=[3,0,0,271,525,0,0,0,3,0,525,3,0,771,1027,1283,1539]) (by decide +kernel) (push w31 (push w1220 (push w1316 (push w138 (push w36 (push w38 (push w39 emptyBook)))))))
def g1318 : Family := [[5,6],[0,6,10],[4,10,13],[13,14,15,16]]
theorem w1318 : Wins g1318 := branching (S:=[g31,g202,g1298,g32,g138,g36,g38,g39]) (c:=[6,0,0,0,262,6,517,0,0,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w31 (push w202 (push w1298 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g1319 : Family := [[5,6,8],[0,6,10],[4,10,13],[13,14,15,16]]
theorem w1319 : Wins g1319 := branching (S:=[g31,g30,g28,g32,g34,g36,g38,g39]) (c:=[6,0,0,0,266,6,522,0,6,0,774,0,0,1034,1286,1542,1798]) (by decide +kernel) (push w31 (push w30 (push w28 (push w32 (push w34 (push w36 (push w38 (push w39 emptyBook))))))))
def g1320 : Family := [[0,3,8]]
theorem w1320 : Wins g1320 := branching (S:=[[]]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1321 : Family := [[0,3,8],[3,11,15],[14,15,16]]
theorem w1321 : Wins g1321 := branching (S:=[g5,g1218,g1320,g37]) (c:=[3,0,0,271,0,0,0,0,3,0,0,3,0,0,527,771,527]) (by decide +kernel) (push w5 (push w1218 (push w1320 (push w37 emptyBook))))
def g1322 : Family := [[0,3,8],[4,13],[3,11,15],[13,14,15,16]]
theorem w1322 : Wins g1322 := branching (S:=[g32,g1219,g1316,g1321,g124]) (c:=[3,0,0,269,525,0,0,0,3,0,0,3,0,772,525,1027,525]) (by decide +kernel) (push w32 (push w1219 (push w1316 (push w1321 (push w124 emptyBook)))))
def g1323 : Family := [[5,6,8],[0,6],[14,15,16]]
theorem w1323 : Wins g1323 := branching (S:=[g5,g596,g35,g37,g10]) (c:=[6,0,0,0,0,6,256,0,6,0,0,0,0,0,518,774,1030]) (by decide +kernel) (push w5 (push w596 (push w35 (push w37 (push w10 emptyBook)))))
def g1324 : Family := [[5,6,8],[0,6,10],[4,10],[14,15,16]]
theorem w1324 : Wins g1324 := branching (S:=[g34,g138,g596,g1323,g317,g318,g319]) (c:=[10,0,0,0,10,262,522,0,262,0,772,0,0,0,1034,1290,1546]) (by decide +kernel) (push w34 (push w138 (push w596 (push w1323 (push w317 (push w318 (push w319 emptyBook)))))))
def g1325 : Family := [[5,6,8],[0,6,10]]
theorem w1325 : Wins g1325 := branching (S:=[[],g262]) (c:=[6,0,0,0,0,6,256,0,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g1326 : Family := [[5,6,8],[0,6,10],[4,10,13],[13,15,16]]
theorem w1326 : Wins g1326 := branching (S:=[g36,g197,g321,g322,g317,g1325]) (c:=[6,0,0,0,266,6,522,0,6,0,774,0,0,1034,0,1293,1293]) (by decide +kernel) (push w36 (push w197 (push w321 (push w322 (push w317 (push w1325 emptyBook))))))
def g1327 : Family := [[5,6,8],[0,6,10],[4,10,13],[13,14,16]]
theorem w1327 : Wins g1327 := branching (S:=[g38,g198,g325,g124,g318,g1325]) (c:=[6,0,0,0,266,6,522,0,6,0,774,0,0,1034,1293,0,1293]) (by decide +kernel) (push w38 (push w198 (push w325 (push w124 (push w318 (push w1325 emptyBook))))))
def g1328 : Family := [[5,6,8],[0,6,10],[4,10,13],[13,14,15]]
theorem w1328 : Wins g1328 := branching (S:=[g39,g199,g327,g328,g319,g1325]) (c:=[6,0,0,0,266,6,522,0,6,0,774,0,0,1034,1293,1293,0]) (by decide +kernel) (push w39 (push w199 (push w327 (push w328 (push w319 (push w1325 emptyBook))))))
def g1329 : Family := [[0,3,8],[5,6,8],[3,6,9],[0,6,10],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w1329 : Wins g1329 := branching (S:=[g40,g1224,g1315,g1317,g1300,g1318,g1319,g1322,g1324,g1326,g1327,g1328]) (c:=[3,0,0,262,515,774,1027,0,1283,1539,1798,1539,0,2051,2307,2563,2819]) (by decide +kernel) (push w40 (push w1224 (push w1315 (push w1317 (push w1300 (push w1318 (push w1319 (push w1322 (push w1324 (push w1326 (push w1327 (push w1328 emptyBook))))))))))))
def g1330 : Family := [[6,9],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1330 : Wins g1330 := branching (S:=[g2,g19,g1232,g42,g43,g44,g45,g46]) (c:=[0,0,0,0,9,0,265,0,0,518,265,265,777,1033,1289,1545,1801]) (by decide +kernel) (push w2 (push w19 (push w1232 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1331 : Family := [[3,9],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1331 : Wins g1331 := branching (S:=[g19,g2,g1232,g42,g43,g44,g45,g46]) (c:=[0,0,0,9,265,0,0,0,0,515,9,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w19 (push w2 (push w1232 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1332 : Family := [[0,6,10],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w1332 : Wins g1332 := branching (S:=[g19,g1254,g1255,g42,g43,g44,g45,g1257]) (c:=[10,0,0,0,268,0,10,0,0,0,524,10,778,1034,1290,1546,1804]) (by decide +kernel) (push w19 (push w1254 (push w1255 (push w42 (push w43 (push w44 (push w45 (push w1257 emptyBook))))))))
def g1333 : Family := [[3,6,9],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w1333 : Wins g1333 := branching (S:=[g19,g1248,g1247,g42,g43,g44,g45,g1252]) (c:=[0,0,0,9,268,0,9,0,0,524,0,9,777,1033,1289,1545,1804]) (by decide +kernel) (push w19 (push w1248 (push w1247 (push w42 (push w43 (push w44 (push w45 (push w1252 emptyBook))))))))
def g1334 : Family := [[3,6,9],[9,10,12],[4,12,16],[13,14,15,16]]
theorem w1334 : Wins g1334 := branching (S:=[g19,g1248,g1247,g42,g43,g44,g45,g1252]) (c:=[0,0,0,9,268,0,9,0,0,524,9,0,777,1033,1289,1545,1804]) (by decide +kernel) (push w19 (push w1248 (push w1247 (push w42 (push w43 (push w44 (push w45 (push w1252 emptyBook))))))))
def g1335 : Family := [[3,6],[10,11]]
theorem w1335 : Wins g1335 := branching (S:=[g452,g1286]) (c:=[0,0,0,6,0,0,3,0,0,0,267,266,0,0,0,0,0]) (by decide +kernel) (push w452 (push w1286 emptyBook))
def g1336 : Family := [[3,6,9],[9,10,11],[13,14,15]]
theorem w1336 : Wins g1336 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g1337 : Family := [[3,6,9],[9,10,11],[4,16],[13,14,15,16]]
theorem w1337 : Wins g1337 := branching (S:=[g42,g1249,g1335,g1336]) (c:=[0,0,0,9,272,0,9,0,0,528,9,9,0,272,272,272,772]) (by decide +kernel) (push w42 (push w1249 (push w1335 (push w1336 emptyBook))))
def g1338 : Family := [[3,6,9],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w1338 : Wins g1338 := branching (S:=[g43,g1250,g1263,g1249,g1264]) (c:=[0,0,0,9,272,0,9,0,0,524,9,9,784,0,272,272,1036]) (by decide +kernel) (push w43 (push w1250 (push w1263 (push w1249 (push w1264 emptyBook)))))
def g1339 : Family := [[3,6,9],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w1339 : Wins g1339 := branching (S:=[g44,g1250,g1266,g1249,g1267]) (c:=[0,0,0,9,272,0,9,0,0,524,9,9,784,272,0,272,1036]) (by decide +kernel) (push w44 (push w1250 (push w1266 (push w1249 (push w1267 emptyBook)))))
def g1340 : Family := [[3,6,9],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w1340 : Wins g1340 := branching (S:=[g45,g1250,g1269,g1249,g1270]) (c:=[0,0,0,9,272,0,9,0,0,524,9,9,784,272,272,0,1036]) (by decide +kernel) (push w45 (push w1250 (push w1269 (push w1249 (push w1270 emptyBook)))))
def g1341 : Family := [[3,6,9],[9,10,11,12],[4,12],[13,14,15]]
theorem w1341 : Wins g1341 := branching (S:=[g46,g1252,g1293,g1336,g1264,g1267,g1270]) (c:=[0,0,0,9,268,0,9,0,0,524,268,268,772,1036,1292,1548,0]) (by decide +kernel) (push w46 (push w1252 (push w1293 (push w1336 (push w1264 (push w1267 (push w1270 emptyBook)))))))
def g1342 : Family := [[0,3],[3,6,9],[0,6,10],[9,10,11,12],[4,12,16],[13,14,15,16]]
theorem w1342 : Wins g1342 := branching (S:=[g47,g1330,g1253,g1331,g1332,g1333,g1334,g1337,g1338,g1339,g1340,g1341]) (c:=[3,0,0,256,512,0,768,0,0,1027,1280,1536,1792,2048,2304,2560,2816]) (by decide +kernel) (push w47 (push w1330 (push w1253 (push w1331 (push w1332 (push w1333 (push w1334 (push w1337 (push w1338 (push w1339 (push w1340 (push w1341 emptyBook))))))))))))
def g1343 : Family := [[6,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1343 : Wins g1343 := branching (S:=[g1,g18,g19,g1302,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,10,0,266,0,522,0,774,266,1034,1290,1546,1802,2058]) (by decide +kernel) (push w1 (push w18 (push w19 (push w1302 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1344 : Family := [[0,3,8],[13,14,15,16]]
theorem w1344 : Wins g1344 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1345 : Family := [[0,3],[13,14,15,16]]
theorem w1345 : Wins g1345 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1346 : Family := [[0,3]]
theorem w1346 : Wins g1346 := branching (S:=[[]]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1347 : Family := [[0,3,8],[4,8,16],[13,14,15,16]]
theorem w1347 : Wins g1347 := branching (S:=[g3,g1346,g5,g6,g7,g0]) (c:=[8,0,0,8,8,0,0,0,272,0,0,0,0,520,776,1032,1288]) (by decide +kernel) (push w3 (push w1346 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1348 : Family := [[0,3,8],[14,15,16]]
theorem w1348 : Wins g1348 := branching (S:=[g5,g1320]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w1320 emptyBook))
def g1349 : Family := [[0,3,8],[13,15,16]]
theorem w1349 : Wins g1349 := branching (S:=[g6,g1320]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w1320 emptyBook))
def g1350 : Family := [[0,3,8],[13,14,16]]
theorem w1350 : Wins g1350 := branching (S:=[g7,g1320]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w1320 emptyBook))
def g1351 : Family := [[0,3,8],[13,14,15]]
theorem w1351 : Wins g1351 := branching (S:=[g0,g1320]) (c:=[3,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1320 emptyBook))
def g1352 : Family := [[0,3,8],[11,12],[4,8,12,16],[13,14,15,16]]
theorem w1352 : Wins g1352 := branching (S:=[g140,g1344,g1345,g1347,g1348,g1349,g1350,g1351]) (c:=[8,0,0,8,268,0,0,0,524,0,0,268,779,1036,1292,1548,1804]) (by decide +kernel) (push w140 (push w1344 (push w1345 (push w1347 (push w1348 (push w1349 (push w1350 (push w1351 emptyBook))))))))
def g1353 : Family := [[0,6,10],[10,12],[4,8,12,16],[13,14,15,16]]
theorem w1353 : Wins g1353 := branching (S:=[g18,g1,g19,g1255,g20,g23,g24,g25,g26]) (c:=[10,0,0,0,266,0,10,0,522,0,780,0,1034,1290,1546,1802,2058]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1255 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1354 : Family := [[0,6]]
theorem w1354 : Wins g1354 := branching (S:=[[]]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1355 : Family := [[0,6],[4,8,16],[13,14,15,16]]
theorem w1355 : Wins g1355 := branching (S:=[g20,g1354,g65]) (c:=[6,0,0,0,272,0,0,0,272,0,0,0,0,272,272,272,512]) (by decide +kernel) (push w20 (push w1354 (push w65 emptyBook)))
def g1356 : Family := [[0,6,10],[10,11],[4,8,16],[13,14,15,16]]
theorem w1356 : Wins g1356 := branching (S:=[g20,g9,g42,g1355,g62,g63,g64,g65]) (c:=[10,0,0,0,266,0,10,0,522,0,779,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w1355 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1357 : Family := [[0,6],[14,15,16]]
theorem w1357 : Wins g1357 := branching (S:=[g5,g35,g37,g10]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g1358 : Family := [[0,6,10],[10,11,12]]
theorem w1358 : Wins g1358 := branching (S:=[[],g128]) (c:=[10,0,0,0,0,0,10,0,0,0,256,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g1359 : Family := [[0,6,10],[10,11,12],[4,8,12,16],[14,15,16]]
theorem w1359 : Wins g1359 := branching (S:=[g23,g11,g43,g1357,g62,g1358,g69]) (c:=[10,0,0,0,266,0,10,0,522,0,780,10,1034,0,1296,1296,1546]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1357 (push w62 (push w1358 (push w69 emptyBook)))))))
def g1360 : Family := [[0,6],[13,15,16]]
theorem w1360 : Wins g1360 := branching (S:=[g6,g35,g112,g12]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,256,0,512,768]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1361 : Family := [[0,6,10],[10,11,12],[4,8,12,16],[13,15,16]]
theorem w1361 : Wins g1361 := branching (S:=[g24,g13,g44,g1360,g63,g1358,g73]) (c:=[10,0,0,0,266,0,10,0,522,0,780,10,1034,1296,0,1296,1546]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1360 (push w63 (push w1358 (push w73 emptyBook)))))))
def g1362 : Family := [[0,6],[13,14,16]]
theorem w1362 : Wins g1362 := branching (S:=[g7,g37,g112,g14]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,256,512,0,768]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g1363 : Family := [[0,6,10],[10,11,12],[4,8,12,16],[13,14,16]]
theorem w1363 : Wins g1363 := branching (S:=[g25,g15,g45,g1362,g64,g1358,g76]) (c:=[10,0,0,0,266,0,10,0,522,0,780,10,1034,1296,1296,0,1546]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1362 (push w64 (push w1358 (push w76 emptyBook)))))))
def g1364 : Family := [[0,6],[13,14,15]]
theorem w1364 : Wins g1364 := branching (S:=[g0,g10,g12,g14]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1365 : Family := [[0,6,10],[10,11,12],[4,8,12],[13,14,15]]
theorem w1365 : Wins g1365 := branching (S:=[g26,g1257,g1364,g65,g69,g73,g76]) (c:=[10,0,0,0,268,0,10,0,268,0,524,10,778,1034,1290,1546,0]) (by decide +kernel) (push w26 (push w1257 (push w1364 (push w65 (push w69 (push w73 (push w76 emptyBook)))))))
def g1366 : Family := [[0,3,8],[3,6],[0,6,10],[10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1366 : Wins g1366 := branching (S:=[g1343,g1233,g1258,g1303,g1332,g1352,g1353,g1356,g1359,g1361,g1363,g1365]) (c:=[3,0,0,262,515,0,771,0,1027,0,1286,1539,1795,2051,2307,2563,2819]) (by decide +kernel) (push w1343 (push w1233 (push w1258 (push w1303 (push w1332 (push w1352 (push w1353 (push w1356 (push w1359 (push w1361 (push w1363 (push w1365 emptyBook))))))))))))
def g1367 : Family := [[3,8],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1367 : Wins g1367 := branching (S:=[g96,g41,g140,g151,g152,g153,g154,g155,g156]) (c:=[0,0,0,8,8,0,0,0,259,520,0,776,1032,1288,1544,1800,2056]) (by decide +kernel) (push w96 (push w41 (push w140 (push w151 (push w152 (push w153 (push w154 (push w155 (push w156 emptyBook)))))))))
def g1368 : Family := [[6,9],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1368 : Wins g1368 := branching (S:=[g1,g18,g19,g1302,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,9,0,265,0,521,774,0,265,1033,1289,1545,1801,2057]) (by decide +kernel) (push w1 (push w18 (push w19 (push w1302 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1369 : Family := [[3,9],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1369 : Wins g1369 := branching (S:=[g18,g1,g19,g1302,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,0,0,521,771,0,9,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1302 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1370 : Family := [[3,6,9],[9,12],[4,8,12,16],[13,14,15,16]]
theorem w1370 : Wins g1370 := branching (S:=[g18,g1,g19,g1247,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,9,0,521,780,0,0,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1247 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1371 : Family := [[3,6],[4,8,16],[13,14,15,16]]
theorem w1371 : Wins g1371 := branching (S:=[g20,g1286,g65]) (c:=[0,0,0,6,272,0,3,0,272,0,0,0,0,272,272,272,515]) (by decide +kernel) (push w20 (push w1286 (push w65 emptyBook)))
def g1372 : Family := [[3,6,9],[9,11],[4,8,16],[13,14,15,16]]
theorem w1372 : Wins g1372 := branching (S:=[g20,g9,g42,g1371,g62,g63,g64,g65]) (c:=[0,0,0,9,265,0,9,0,521,779,0,9,0,1033,1289,1545,1801]) (by decide +kernel) (push w20 (push w9 (push w42 (push w1371 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1373 : Family := [[3,6,9],[9,11,12]]
theorem w1373 : Wins g1373 := branching (S:=[[],g128]) (c:=[0,0,0,9,0,0,9,0,0,259,0,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g1374 : Family := [[3,6,9],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w1374 : Wins g1374 := branching (S:=[g23,g11,g43,g1263,g62,g1373,g69]) (c:=[0,0,0,9,265,0,9,0,521,780,0,9,1033,0,1296,1296,1545]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1263 (push w62 (push w1373 (push w69 emptyBook)))))))
def g1375 : Family := [[3,6,9],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w1375 : Wins g1375 := branching (S:=[g24,g13,g44,g1266,g63,g1373,g73]) (c:=[0,0,0,9,265,0,9,0,521,780,0,9,1033,1296,0,1296,1545]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1266 (push w63 (push w1373 (push w73 emptyBook)))))))
def g1376 : Family := [[3,6,9],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w1376 : Wins g1376 := branching (S:=[g25,g15,g45,g1269,g64,g1373,g76]) (c:=[0,0,0,9,265,0,9,0,521,780,0,9,1033,1296,1296,0,1545]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1269 (push w64 (push w1373 (push w76 emptyBook)))))))
def g1377 : Family := [[3,6,9],[9,11,12],[4,8,12],[13,14,15]]
theorem w1377 : Wins g1377 := branching (S:=[g26,g1252,g1293,g65,g69,g73,g76]) (c:=[0,0,0,9,268,0,9,0,268,524,0,9,777,1033,1289,1545,0]) (by decide +kernel) (push w26 (push w1252 (push w1293 (push w65 (push w69 (push w73 (push w76 emptyBook)))))))
def g1378 : Family := [[0,3,8],[3,6,9],[0,6],[9,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1378 : Wins g1378 := branching (S:=[g1367,g1368,g1259,g1369,g1333,g1352,g1370,g1372,g1374,g1375,g1376,g1377]) (c:=[6,0,0,256,512,0,768,0,1024,1286,0,1536,1792,2048,2304,2560,2816]) (by decide +kernel) (push w1367 (push w1368 (push w1259 (push w1369 (push w1333 (push w1352 (push w1370 (push w1372 (push w1374 (push w1375 (push w1376 (push w1377 emptyBook))))))))))))
def g1379 : Family := [[6,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1379 : Wins g1379 := branching (S:=[g1,g18,g19,g1306,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,10,0,266,0,522,266,774,0,1034,1290,1546,1802,2058]) (by decide +kernel) (push w1 (push w18 (push w19 (push w1306 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1380 : Family := [[10,12],[4,8,12,16],[13,14,15,16]]
theorem w1380 : Wins g1380 := branching (S:=[g3,g20,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,12,0,12,0,266,524,780,1036,1292]) (by decide +kernel) (push w3 (push w20 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1381 : Family := [[6,9],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1381 : Wins g1381 := branching (S:=[g1,g18,g19,g1380,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,9,0,265,0,521,774,265,0,1033,1289,1545,1801,2057]) (by decide +kernel) (push w1 (push w18 (push w19 (push w1380 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1382 : Family := [[3,9],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1382 : Wins g1382 := branching (S:=[g18,g1,g19,g1380,g20,g23,g24,g25,g26]) (c:=[0,0,0,9,265,0,0,0,521,771,9,0,1033,1289,1545,1801,2057]) (by decide +kernel) (push w18 (push w1 (push w19 (push w1380 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1383 : Family := [[6,10],[13,14,15,16]]
theorem w1383 : Wins g1383 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,10,0,0,0,6,0,0,262,518,774,1030]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1384 : Family := [[0,3,8],[0,6,10],[4,8,16],[13,14,15,16]]
theorem w1384 : Wins g1384 := branching (S:=[g1383,g20,g1254,g42,g62,g63,g64,g1257]) (c:=[8,0,0,256,520,0,256,0,768,0,256,0,0,1024,1280,1536,1800]) (by decide +kernel) (push w1383 (push w20 (push w1254 (push w42 (push w62 (push w63 (push w64 (push w1257 emptyBook))))))))
def g1385 : Family := [[3,6,9],[9,10,12]]
theorem w1385 : Wins g1385 := branching (S:=[[],g451]) (c:=[0,0,0,9,0,0,9,0,0,259,9,0,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w451 emptyBook))
def g1386 : Family := [[3,6,9],[9,10,12],[4,8,12,16],[14,15,16]]
theorem w1386 : Wins g1386 := branching (S:=[g23,g11,g43,g1263,g62,g1385,g69]) (c:=[0,0,0,9,265,0,9,0,521,780,9,0,1033,0,1296,1296,1545]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1263 (push w62 (push w1385 (push w69 emptyBook)))))))
def g1387 : Family := [[3,6,9],[9,10,12],[4,8,12,16],[13,15,16]]
theorem w1387 : Wins g1387 := branching (S:=[g24,g13,g44,g1266,g63,g1385,g73]) (c:=[0,0,0,9,265,0,9,0,521,780,9,0,1033,1296,0,1296,1545]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1266 (push w63 (push w1385 (push w73 emptyBook)))))))
def g1388 : Family := [[3,6,9],[9,10,12],[4,8,12,16],[13,14,16]]
theorem w1388 : Wins g1388 := branching (S:=[g25,g15,g45,g1269,g64,g1385,g76]) (c:=[0,0,0,9,265,0,9,0,521,780,9,0,1033,1296,1296,0,1545]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1269 (push w64 (push w1385 (push w76 emptyBook)))))))
def g1389 : Family := [[3,6,9],[9,10,12],[4,8,12],[13,14,15]]
theorem w1389 : Wins g1389 := branching (S:=[g26,g1252,g1293,g65,g69,g73,g76]) (c:=[0,0,0,9,268,0,9,0,268,524,9,0,777,1033,1289,1545,0]) (by decide +kernel) (push w26 (push w1252 (push w1293 (push w65 (push w69 (push w73 (push w76 emptyBook)))))))
def g1390 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,12],[4,8,12,16],[13,14,15,16]]
theorem w1390 : Wins g1390 := branching (S:=[g1379,g1381,g1260,g1382,g1334,g1353,g1370,g1384,g1386,g1387,g1388,g1389]) (c:=[3,0,0,256,512,0,768,0,1024,1283,1536,0,1801,2048,2304,2560,2816]) (by decide +kernel) (push w1379 (push w1381 (push w1260 (push w1382 (push w1334 (push w1353 (push w1370 (push w1384 (push w1386 (push w1387 (push w1388 (push w1389 emptyBook))))))))))))
def g1391 : Family := [[6,9],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1391 : Wins g1391 := branching (S:=[g9,g20,g42,g1283,g62,g63,g64,g65]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,0,1033,1289,1545,1801]) (by decide +kernel) (push w9 (push w20 (push w42 (push w1283 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1392 : Family := [[3,9],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1392 : Wins g1392 := branching (S:=[g20,g9,g42,g1283,g62,g63,g64,g65]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,0,1033,1289,1545,1801]) (by decide +kernel) (push w20 (push w9 (push w42 (push w1283 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g1393 : Family := [[3,6,9],[9,10,11],[4,8,16],[14,15,16]]
theorem w1393 : Wins g1393 := branching (S:=[g62,g1249,g1335,g413]) (c:=[0,0,0,9,272,0,9,0,272,528,9,9,0,0,272,272,777]) (by decide +kernel) (push w62 (push w1249 (push w1335 (push w413 emptyBook))))
def g1394 : Family := [[3,6,9],[9,10,11],[4,8,16],[13,15,16]]
theorem w1394 : Wins g1394 := branching (S:=[g63,g1249,g1335,g415]) (c:=[0,0,0,9,272,0,9,0,272,528,9,9,0,272,0,272,777]) (by decide +kernel) (push w63 (push w1249 (push w1335 (push w415 emptyBook))))
def g1395 : Family := [[3,6,9],[9,10,11],[4,8,16],[13,14,16]]
theorem w1395 : Wins g1395 := branching (S:=[g64,g1249,g1335,g417]) (c:=[0,0,0,9,272,0,9,0,272,528,9,9,0,272,272,0,777]) (by decide +kernel) (push w64 (push w1249 (push w1335 (push w417 emptyBook))))
def g1396 : Family := [[3,6,9],[0,6,10],[9,10,11],[13,14,15]]
theorem w1396 : Wins g1396 := branching (S:=[g169,g1272,g419,g54,g1257,g420,g421,g422]) (c:=[6,0,0,6,0,0,265,0,0,518,774,1033,0,1286,1542,1798,0]) (by decide +kernel) (push w169 (push w1272 (push w419 (push w54 (push w1257 (push w420 (push w421 (push w422 emptyBook))))))))
def g1397 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w1397 : Wins g1397 := branching (S:=[g66,g1391,g1262,g1392,g1337,g1356,g1372,g1384,g1393,g1394,g1395,g1396]) (c:=[3,0,0,256,520,0,768,0,1024,1283,1536,1801,0,2048,2304,2560,2824]) (by decide +kernel) (push w66 (push w1391 (push w1262 (push w1392 (push w1337 (push w1356 (push w1372 (push w1384 (push w1393 (push w1394 (push w1395 (push w1396 emptyBook))))))))))))
def g1398 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1398 : Wins g1398 := branching (S:=[g11,g23,g43,g1285,g62,g67,g68,g69]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,0,1289,1545,1801]) (by decide +kernel) (push w11 (push w23 (push w43 (push w1285 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g1399 : Family := [[3,9],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1399 : Wins g1399 := branching (S:=[g23,g11,g43,g1285,g62,g67,g68,g69]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,1033,0,1289,1545,1801]) (by decide +kernel) (push w23 (push w11 (push w43 (push w1285 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
end StripBook.Higher.Jagged.Sharp
