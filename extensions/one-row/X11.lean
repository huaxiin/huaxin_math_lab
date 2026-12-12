import X10
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g2200 : Family := [[1,6,11]]
theorem w2200 : Wins g2200 := branching (S:=[[]]) (c:=[0,6,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2201 : Family := [[1,6,11],[13,14,15]]
theorem w2201 : Wins g2201 := branching (S:=[g0,g2200]) (c:=[0,6,0,0,0,0,1,0,0,0,0,1,0,270,269,269,0]) (by decide +kernel) (push w0 (push w2200 emptyBook))
def g2202 : Family := [[1,3,4],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2202 : Wins g2202 := branching (S:=[g555,g2199,g2195,g2196,g2201]) (c:=[0,4,0,260,528,0,784,0,0,0,0,784,784,784,784,784,1028]) (by decide +kernel) (push w555 (push w2199 (push w2195 (push w2196 (push w2201 emptyBook)))))
def g2203 : Family := [[1,3,4],[1,6,11,16],[4,16],[13,14,15,16]]
theorem w2203 : Wins g2203 := branching (S:=[g555,g2199,g2195,g2196,g2201]) (c:=[0,4,0,260,528,0,784,0,0,0,0,784,0,784,784,784,1028]) (by decide +kernel) (push w555 (push w2199 (push w2195 (push w2196 (push w2201 emptyBook)))))
def g2204 : Family := [[1,3,4],[1,5,9],[3,6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2204 : Wins g2204 := branching (S:=[g949,g1330,g1253,g1279,g2197,g2198,g2202,g1334,g2203,g1338,g1339,g1340,g1341]) (c:=[0,9,0,257,513,769,1033,0,0,1281,1545,1793,2057,2305,2561,2817,3073]) (by decide +kernel) (push w949 (push w1330 (push w1253 (push w1279 (push w2197 (push w2198 (push w2202 (push w1334 (push w2203 (push w1338 (push w1339 (push w1340 (push w1341 emptyBook)))))))))))))
def g2205 : Family := [[1,2]]
theorem w2205 : Wins g2205 := branching (S:=[[]]) (c:=[0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2206 : Family := [[1,2,4]]
theorem w2206 : Wins g2206 := branching (S:=[[]]) (c:=[0,2,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2207 : Family := [[1,2,4],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2207 : Wins g2207 := branching (S:=[g555,g2199,g2205,g2206,g2201]) (c:=[0,4,260,0,528,0,784,0,0,0,0,784,784,784,784,784,1028]) (by decide +kernel) (push w555 (push w2199 (push w2205 (push w2206 (push w2201 emptyBook)))))
def g2208 : Family := [[1,2,4],[1,11,16],[4,12,16],[13,14,15,16]]
theorem w2208 : Wins g2208 := branching (S:=[g580,g19,g2205,g2206,g46]) (c:=[0,16,257,0,528,0,0,0,0,0,0,784,784,784,784,784,1025]) (by decide +kernel) (push w580 (push w19 (push w2205 (push w2206 (push w46 emptyBook)))))
def g2209 : Family := [[2,4],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w2209 : Wins g2209 := branching (S:=[g95,g1427,g140,g141,g142,g144,g145,g146,g147]) (c:=[0,0,4,0,258,0,0,0,0,0,516,772,1028,1284,1540,1796,2052]) (by decide +kernel) (push w95 (push w1427 (push w140 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook)))))))))
def g2210 : Family := [[1,2,4],[1,5],[10,11,12],[4,12,16],[13,14,15,16]]
theorem w2210 : Wins g2210 := branching (S:=[g2209,g1232,g1427,g1594,g1596,g1590,g1591,g1605,g1592,g1610]) (c:=[0,5,257,0,513,257,0,0,0,0,769,1025,1281,1537,1793,2049,2305]) (by decide +kernel) (push w2209 (push w1232 (push w1427 (push w1594 (push w1596 (push w1590 (push w1591 (push w1605 (push w1592 (push w1610 emptyBook))))))))))
def g2211 : Family := [[1,2,4],[1,6,16],[4,12,16],[13,14,15,16]]
theorem w2211 : Wins g2211 := branching (S:=[g580,g19,g2205,g2206,g46]) (c:=[0,16,257,0,528,0,784,0,0,0,0,0,784,784,784,784,1025]) (by decide +kernel) (push w580 (push w19 (push w2205 (push w2206 (push w46 emptyBook)))))
def g2212 : Family := [[1,2,4],[1,6,11,16],[4,16],[13,14,15,16]]
theorem w2212 : Wins g2212 := branching (S:=[g555,g2199,g2205,g2206,g2201]) (c:=[0,4,260,0,528,0,784,0,0,0,0,784,0,784,784,784,1028]) (by decide +kernel) (push w555 (push w2199 (push w2205 (push w2206 (push w2201 emptyBook)))))
def g2213 : Family := [[1,6,11,16],[14,15,16]]
theorem w2213 : Wins g2213 := branching (S:=[[],g2200]) (c:=[0,16,0,0,0,0,16,0,0,0,0,16,0,0,16,16,270]) (by decide +kernel) (push noGoals (push w2200 emptyBook))
def g2214 : Family := [[1,6,11],[14,15]]
theorem w2214 : Wins g2214 := branching (S:=[g10,g2200]) (c:=[0,6,0,0,0,0,1,0,0,0,0,1,0,0,271,270,0]) (by decide +kernel) (push w10 (push w2200 emptyBook))
def g2215 : Family := [[1,2,4],[1,6,11,16],[4,12,16],[14,15,16]]
theorem w2215 : Wins g2215 := branching (S:=[g580,g2213,g2205,g2206,g2214]) (c:=[0,16,260,0,528,0,784,0,0,0,0,784,784,0,784,784,1028]) (by decide +kernel) (push w580 (push w2213 (push w2205 (push w2206 (push w2214 emptyBook)))))
def g2216 : Family := [[1,6,11,16],[13,15,16]]
theorem w2216 : Wins g2216 := branching (S:=[[],g2200]) (c:=[0,16,0,0,0,0,16,0,0,0,0,16,0,16,0,16,269]) (by decide +kernel) (push noGoals (push w2200 emptyBook))
def g2217 : Family := [[1,6,11],[13,15]]
theorem w2217 : Wins g2217 := branching (S:=[g12,g2200]) (c:=[0,6,0,0,0,0,1,0,0,0,0,1,0,271,0,269,0]) (by decide +kernel) (push w12 (push w2200 emptyBook))
def g2218 : Family := [[1,2,4],[1,6,11,16],[4,12,16],[13,15,16]]
theorem w2218 : Wins g2218 := branching (S:=[g580,g2216,g2205,g2206,g2217]) (c:=[0,16,260,0,528,0,784,0,0,0,0,784,784,784,0,784,1028]) (by decide +kernel) (push w580 (push w2216 (push w2205 (push w2206 (push w2217 emptyBook)))))
def g2219 : Family := [[1,6,11,16],[13,14,16]]
theorem w2219 : Wins g2219 := branching (S:=[[],g2200]) (c:=[0,16,0,0,0,0,16,0,0,0,0,16,0,16,16,0,269]) (by decide +kernel) (push noGoals (push w2200 emptyBook))
def g2220 : Family := [[1,6,11],[13,14]]
theorem w2220 : Wins g2220 := branching (S:=[g14,g2200]) (c:=[0,6,0,0,0,0,1,0,0,0,0,1,0,270,269,0,0]) (by decide +kernel) (push w14 (push w2200 emptyBook))
def g2221 : Family := [[1,2,4],[1,6,11,16],[4,12,16],[13,14,16]]
theorem w2221 : Wins g2221 := branching (S:=[g580,g2219,g2205,g2206,g2220]) (c:=[0,16,260,0,528,0,784,0,0,0,0,784,784,784,784,0,1028]) (by decide +kernel) (push w580 (push w2219 (push w2205 (push w2206 (push w2220 emptyBook)))))
def g2222 : Family := [[1,2],[1,6,11],[13,14,15]]
theorem w2222 : Wins g2222 := branching (S:=[g456,g0,g10,g12,g14]) (c:=[0,2,257,0,0,0,257,0,0,0,0,257,0,513,769,1025,0]) (by decide +kernel) (push w456 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g2223 : Family := [[1,2,4],[1,6,11],[4,12],[13,14,15]]
theorem w2223 : Wins g2223 := branching (S:=[g456,g2201,g2222,g46,g2214,g2217,g2220]) (c:=[0,4,260,0,524,0,769,0,0,0,0,769,260,1028,1284,1540,0]) (by decide +kernel) (push w456 (push w2201 (push w2222 (push w46 (push w2214 (push w2217 (push w2220 emptyBook)))))))
def g2224 : Family := [[1,2,4],[1,5,9],[6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2224 : Wins g2224 := branching (S:=[g622,g1330,g1430,g2207,g2208,g2210,g2211,g2212,g2215,g2218,g2221,g2223]) (c:=[0,9,257,0,513,777,1033,0,0,1286,777,1545,1801,2057,2313,2569,2825]) (by decide +kernel) (push w622 (push w1330 (push w1430 (push w2207 (push w2208 (push w2210 (push w2211 (push w2212 (push w2215 (push w2218 (push w2221 (push w2223 emptyBook))))))))))))
def g2225 : Family := [[1,2,3]]
theorem w2225 : Wins g2225 := branching (S:=[[]]) (c:=[0,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2226 : Family := [[1,2,3],[1,11],[13,14,15]]
theorem w2226 : Wins g2226 := branching (S:=[g779,g0,g10,g12,g14]) (c:=[0,11,257,257,0,0,0,0,0,0,0,257,0,513,769,1025,0]) (by decide +kernel) (push w779 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g2227 : Family := [[1,2,3],[1,11,16],[12,16],[13,14,15,16]]
theorem w2227 : Wins g2227 := branching (S:=[g728,g2195,g2205,g2225,g2226]) (c:=[0,16,272,528,0,0,0,0,0,0,0,784,784,784,784,784,1036]) (by decide +kernel) (push w728 (push w2195 (push w2205 (push w2225 (push w2226 emptyBook)))))
def g2228 : Family := [[3,6],[10,11,12],[12,16],[13,14,15,16]]
theorem w2228 : Wins g2228 := branching (S:=[g1427,g1247,g1335,g1263,g1266,g1269,g1293]) (c:=[0,0,0,6,0,0,3,0,0,0,268,268,528,780,1036,1292,1548]) (by decide +kernel) (push w1427 (push w1247 (push w1335 (push w1263 (push w1266 (push w1269 (push w1293 emptyBook)))))))
def g2229 : Family := [[1,2,3],[1,6,11],[13,14,15]]
theorem w2229 : Wins g2229 := branching (S:=[g456,g0,g10,g12,g14]) (c:=[0,2,257,257,0,0,257,0,0,0,0,257,0,513,769,1025,0]) (by decide +kernel) (push w456 (push w0 (push w10 (push w12 (push w14 emptyBook)))))
def g2230 : Family := [[1,2,3],[1,6,11,16],[12,16],[13,14,15,16]]
theorem w2230 : Wins g2230 := branching (S:=[g728,g2195,g2205,g2225,g2229]) (c:=[0,16,272,528,0,0,784,0,0,0,0,784,784,784,784,784,1036]) (by decide +kernel) (push w728 (push w2195 (push w2205 (push w2225 (push w2229 emptyBook)))))
def g2231 : Family := [[3,6],[10,12]]
theorem w2231 : Wins g2231 := branching (S:=[g451,g1286]) (c:=[0,0,0,6,0,0,3,0,0,0,268,0,266,0,0,0,0]) (by decide +kernel) (push w451 (push w1286 emptyBook))
def g2232 : Family := [[1,2,3],[1,5,9],[3,6,9],[9,10,12]]
theorem w2232 : Wins g2232 := branching (S:=[g728,g2195,g2205,g2225,g2231]) (c:=[0,9,265,521,0,777,777,0,0,1025,777,0,777,0,0,0,0]) (by decide +kernel) (push w728 (push w2195 (push w2205 (push w2225 (push w2231 emptyBook)))))
def g2233 : Family := [[1,2,3],[1,5,9],[3,6,9],[9,10,11]]
theorem w2233 : Wins g2233 := branching (S:=[g728,g2195,g2205,g2225,g1335]) (c:=[0,9,265,521,0,777,777,0,0,1025,777,777,0,0,0,0,0]) (by decide +kernel) (push w728 (push w2195 (push w2205 (push w2225 (push w1335 emptyBook)))))
def g2234 : Family := [[3,6],[10,11,12]]
theorem w2234 : Wins g2234 := branching (S:=[g143,g128,g451,g452]) (c:=[0,0,0,6,0,0,3,0,0,0,259,515,771,0,0,0,0]) (by decide +kernel) (push w143 (push w128 (push w451 (push w452 emptyBook))))
def g2235 : Family := [[1,2,3],[1,5,9],[3,6,9],[9,10,11,12]]
theorem w2235 : Wins g2235 := branching (S:=[g728,g1250,g2205,g2225,g2234]) (c:=[0,9,257,521,0,777,777,0,0,1025,777,777,777,0,0,0,0]) (by decide +kernel) (push w728 (push w1250 (push w2205 (push w2225 (push w2234 emptyBook)))))
def g2236 : Family := [[5,9],[6,11],[13,14,15]]
theorem w2236 : Wins g2236 := branching (S:=[g456,g478,g489,g496,g497]) (c:=[0,0,0,0,0,9,267,0,0,5,0,262,0,517,773,1029,0]) (by decide +kernel) (push w456 (push w478 (push w489 (push w496 (push w497 emptyBook)))))
def g2237 : Family := [[3,9],[13,14,15]]
theorem w2237 : Wins g2237 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,9,0,0,0,0,0,3,0,0,0,259,515,771,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g2238 : Family := [[1,2,3],[1,5,9],[3,6,9],[1,6,11],[13,14,15]]
theorem w2238 : Wins g2238 := branching (S:=[g2236,g1252,g1429,g2237,g1293,g1264,g1267,g1270]) (c:=[0,3,257,513,0,257,769,0,0,1025,0,257,0,1281,1537,1793,0]) (by decide +kernel) (push w2236 (push w1252 (push w1429 (push w2237 (push w1293 (push w1264 (push w1267 (push w1270 emptyBook))))))))
def g2239 : Family := [[1,2,3],[1,5,9],[3,6,9],[9,10,11,12],[1,6,11,16],[12,16],[13,14,15,16]]
theorem w2239 : Wins g2239 := branching (S:=[g951,g1253,g1430,g2227,g2228,g2230,g2232,g2233,g2235,g2238]) (c:=[0,9,257,513,0,257,777,0,0,1025,1289,1552,1808,2064,2064,2064,2316]) (by decide +kernel) (push w951 (push w1253 (push w1430 (push w2227 (push w2228 (push w2230 (push w2232 (push w2233 (push w2235 (push w2238 emptyBook))))))))))
def g2240 : Family := [[1,2,3,4]]
theorem w2240 : Wins g2240 := branching (S:=[[]]) (c:=[0,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2241 : Family := [[1,2,3,4],[1,11,16],[4,12,16],[13,14,15,16]]
theorem w2241 : Wins g2241 := branching (S:=[g730,g2196,g2206,g2225,g2240,g46]) (c:=[0,16,272,528,784,0,0,0,0,0,0,1040,1040,1040,1040,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w46 emptyBook))))))
def g2242 : Family := [[1,2,3,4],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2242 : Wins g2242 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2201]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,1040,1040,1040,1040,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2201 emptyBook))))))
def g2243 : Family := [[1,2,3,4],[1,6,16],[4,12,16],[13,14,15,16]]
theorem w2243 : Wins g2243 := branching (S:=[g730,g2196,g2206,g2225,g2240,g46]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,0,1040,1040,1040,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w46 emptyBook))))))
def g2244 : Family := [[1,2,3,4],[1,6,11,16],[4,16],[13,14,15,16]]
theorem w2244 : Wins g2244 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2201]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,1040,0,1040,1040,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2201 emptyBook))))))
def g2245 : Family := [[1,2,3,4],[1,6,11,16],[4,12,16],[14,15,16]]
theorem w2245 : Wins g2245 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2214]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,1040,1040,0,1040,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2214 emptyBook))))))
def g2246 : Family := [[1,2,3,4],[1,6,11,16],[4,12,16],[13,15,16]]
theorem w2246 : Wins g2246 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2217]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,1040,1040,1040,0,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2217 emptyBook))))))
def g2247 : Family := [[1,2,3,4],[1,6,11,16],[4,12,16],[13,14,16]]
theorem w2247 : Wins g2247 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2220]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,1040,1040,1040,1040,0,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2220 emptyBook))))))
def g2248 : Family := [[1,2,3,4],[1,9],[3,6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2248 : Wins g2248 := branching (S:=[g768,g1279,g2207,g1253,g2241,g2198,g2242,g2243,g2244,g2245,g2246,g2247,g1341]) (c:=[0,9,257,521,769,0,1033,0,0,1281,1545,1801,2057,2313,2569,2825,3073]) (by decide +kernel) (push w768 (push w1279 (push w2207 (push w1253 (push w2241 (push w2198 (push w2242 (push w2243 (push w2244 (push w2245 (push w2246 (push w2247 (push w1341 emptyBook)))))))))))))
def g2249 : Family := [[10,11,12],[11,16],[4,12,16],[13,14,15,16]]
theorem w2249 : Wins g2249 := branching (S:=[g143,g19,g451,g452,g46]) (c:=[0,0,0,0,16,0,0,0,0,0,267,528,784,16,16,16,1035]) (by decide +kernel) (push w143 (push w19 (push w451 (push w452 (push w46 emptyBook)))))
def g2250 : Family := [[1,5],[10,11,12]]
theorem w2250 : Wins g2250 := branching (S:=[g143,g128,g451,g452]) (c:=[0,5,0,0,0,1,0,0,0,0,257,513,769,0,0,0,0]) (by decide +kernel) (push w143 (push w128 (push w451 (push w452 emptyBook))))
def g2251 : Family := [[1,5]]
theorem w2251 : Wins g2251 := branching (S:=[[]]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2252 : Family := [[1,5],[10,11]]
theorem w2252 : Wins g2252 := branching (S:=[g452,g2251]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,0,0,0,0]) (by decide +kernel) (push w452 (push w2251 emptyBook))
def g2253 : Family := [[1,5],[10,11,12],[1,11,16],[4,12,16],[13,14,15,16]]
theorem w2253 : Wins g2253 := branching (S:=[g2249,g2250,g1232,g1594,g1596,g2252,g1610]) (c:=[0,5,0,0,272,513,0,0,0,0,769,1025,1296,272,272,272,1537]) (by decide +kernel) (push w2249 (push w2250 (push w1232 (push w1594 (push w1596 (push w2252 (push w1610 emptyBook)))))))
def g2254 : Family := [[1,2,3,4],[1,16],[4,12,16],[13,14,15,16]]
theorem w2254 : Wins g2254 := branching (S:=[g730,g2196,g2206,g2225,g2240,g46]) (c:=[0,16,272,528,784,0,0,0,0,0,0,0,1040,1040,1040,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w46 emptyBook))))))
def g2255 : Family := [[1,11],[13,14,15]]
theorem w2255 : Wins g2255 := branching (S:=[g0,g10,g12,g14]) (c:=[0,11,0,0,0,0,0,0,0,0,0,1,0,257,513,769,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g2256 : Family := [[1,2,3,4],[1,11,16],[4,16],[13,14,15,16]]
theorem w2256 : Wins g2256 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2255]) (c:=[0,16,272,528,784,0,0,0,0,0,0,1040,0,1040,1040,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2255 emptyBook))))))
def g2257 : Family := [[1,2,3,4],[1,11,16],[4,12,16],[14,15,16]]
theorem w2257 : Wins g2257 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1603]) (c:=[0,16,272,528,784,0,0,0,0,0,0,1040,1040,0,1040,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1603 emptyBook))))))
def g2258 : Family := [[1,2,3,4],[1,11,16],[4,12,16],[13,15,16]]
theorem w2258 : Wins g2258 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1606]) (c:=[0,16,272,528,784,0,0,0,0,0,0,1040,1040,1040,0,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1606 emptyBook))))))
def g2259 : Family := [[1,2,3,4],[1,11,16],[4,12,16],[13,14,16]]
theorem w2259 : Wins g2259 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1608]) (c:=[0,16,272,528,784,0,0,0,0,0,0,1040,1040,1040,1040,0,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1608 emptyBook))))))
def g2260 : Family := [[3,9],[9,10,11],[13,14,15]]
theorem w2260 : Wins g2260 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,9,0,0,0,0,0,259,9,9,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g2261 : Family := [[3,9],[9,10,11,12],[4,12],[13,14,15]]
theorem w2261 : Wins g2261 := branching (S:=[g46,g2237,g1610,g2260,g1603,g1606,g1608]) (c:=[0,0,0,9,268,0,0,0,0,515,9,9,772,1033,1289,1545,0]) (by decide +kernel) (push w46 (push w2237 (push w1610 (push w2260 (push w1603 (push w1606 (push w1608 emptyBook)))))))
def g2262 : Family := [[1,2,3,4],[1,5,9],[3,9],[9,10,11,12],[1,11,16],[4,12,16],[13,14,15,16]]
theorem w2262 : Wins g2262 := branching (S:=[g804,g2197,g2208,g2227,g2241,g2253,g2254,g2256,g2257,g2258,g2259,g2261]) (c:=[0,9,265,521,777,1033,0,0,0,1283,1033,1545,1801,2057,2313,2569,2817]) (by decide +kernel) (push w804 (push w2197 (push w2208 (push w2227 (push w2241 (push w2253 (push w2254 (push w2256 (push w2257 (push w2258 (push w2259 (push w2261 emptyBook))))))))))))
def g2263 : Family := [[5,9],[14,15,16]]
theorem w2263 : Wins g2263 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,0,261,517,773]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g2264 : Family := [[5,9],[4,10,13],[13,14,15,16]]
theorem w2264 : Wins g2264 := branching (S:=[g528,g31,g2263]) (c:=[0,0,0,0,13,265,0,0,0,261,13,0,0,516,13,13,13]) (by decide +kernel) (push w528 (push w31 (push w2263 emptyBook)))
def g2265 : Family := [[5,9],[13,14,16]]
theorem w2265 : Wins g2265 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,261,517,0,773]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g2266 : Family := [[5,9],[11,15],[13,14,15,16]]
theorem w2266 : Wins g2266 := branching (S:=[g106,g528,g2265]) (c:=[0,0,0,0,0,9,0,0,0,5,0,271,0,271,271,523,271]) (by decide +kernel) (push w106 (push w528 (push w2265 emptyBook)))
def g2267 : Family := [[5,9],[10,13],[13,14,15,16]]
theorem w2267 : Wins g2267 := branching (S:=[g202,g528,g2263]) (c:=[0,0,0,0,0,9,0,0,0,5,269,0,0,522,269,269,269]) (by decide +kernel) (push w202 (push w528 (push w2263 emptyBook)))
def g2268 : Family := [[2,3,4],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2268 : Wins g2268 := branching (S:=[g31,g106,g202,g745,g746,g36,g38,g39]) (c:=[0,0,3,260,515,0,0,0,0,0,772,3,0,1028,1283,1539,1795]) (by decide +kernel) (push w31 (push w106 (push w202 (push w745 (push w746 (push w36 (push w38 (push w39 emptyBook))))))))
def g2269 : Family := [[5,9],[3,11,15],[13,14,15,16]]
theorem w2269 : Wins g2269 := branching (S:=[g528,g745,g2265]) (c:=[0,0,0,15,0,265,0,0,0,261,0,15,0,15,15,515,15]) (by decide +kernel) (push w528 (push w745 (push w2265 emptyBook)))
def g2270 : Family := [[5,9],[14,16]]
theorem w2270 : Wins g2270 := branching (S:=[g37,g528]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w528 emptyBook))
def g2271 : Family := [[5,9],[3,11,15],[14,15,16]]
theorem w2271 : Wins g2271 := branching (S:=[g528,g746,g2270]) (c:=[0,0,0,15,0,265,0,0,0,261,0,15,0,0,15,515,15]) (by decide +kernel) (push w528 (push w746 (push w2270 emptyBook)))
def g2272 : Family := [[5,9],[15,16]]
theorem w2272 : Wins g2272 := branching (S:=[g35,g528]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w528 emptyBook))
def g2273 : Family := [[5,9],[4,10,13],[13,15,16]]
theorem w2273 : Wins g2273 := branching (S:=[g528,g36,g2272]) (c:=[0,0,0,0,13,265,0,0,0,261,13,0,0,516,0,13,13]) (by decide +kernel) (push w528 (push w36 (push w2272 emptyBook)))
def g2274 : Family := [[5,9],[4,10,13],[13,14,16]]
theorem w2274 : Wins g2274 := branching (S:=[g528,g38,g2270]) (c:=[0,0,0,0,13,265,0,0,0,261,13,0,0,516,13,0,13]) (by decide +kernel) (push w528 (push w38 (push w2270 emptyBook)))
def g2275 : Family := [[2,3,4],[5,9],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2275 : Wins g2275 := branching (S:=[g2264,g2266,g2267,g2268,g2269,g2271,g2273,g2274,g1176]) (c:=[0,0,3,260,515,777,0,0,0,773,1028,3,0,1284,1539,1795,2051]) (by decide +kernel) (push w2264 (push w2266 (push w2267 (push w2268 (push w2269 (push w2271 (push w2273 (push w2274 (push w1176 emptyBook)))))))))
def g2276 : Family := [[10,13],[3,11,15],[13,14,15,16]]
theorem w2276 : Wins g2276 := branching (S:=[g91,g733,g847,g746,g738]) (c:=[0,0,0,13,0,0,0,0,0,0,269,525,0,778,269,1037,269]) (by decide +kernel) (push w91 (push w733 (push w847 (push w746 (push w738 emptyBook)))))
def g2277 : Family := [[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2277 : Wins g2277 := branching (S:=[g92,g733,g93,g738]) (c:=[0,0,0,15,269,0,0,0,0,0,269,15,0,527,269,781,269]) (by decide +kernel) (push w92 (push w733 (push w93 (push w738 emptyBook))))
def g2278 : Family := [[1,5,9]]
theorem w2278 : Wins g2278 := branching (S:=[[]]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2279 : Family := [[1,5,9],[13,14,16]]
theorem w2279 : Wins g2279 := branching (S:=[g7,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w2278 emptyBook))
def g2280 : Family := [[1,5,9],[3,11,15],[13,14,15,16]]
theorem w2280 : Wins g2280 := branching (S:=[g745,g2278,g2279]) (c:=[0,5,0,271,0,1,0,0,0,1,0,271,0,271,271,515,271]) (by decide +kernel) (push w745 (push w2278 (push w2279 emptyBook)))
def g2281 : Family := [[1,5,9],[14,15,16]]
theorem w2281 : Wins g2281 := branching (S:=[g5,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w2278 emptyBook))
def g2282 : Family := [[1,5,9],[4,10,13],[13,14,15,16]]
theorem w2282 : Wins g2282 := branching (S:=[g31,g2278,g2281]) (c:=[0,5,0,0,269,1,0,0,0,1,269,0,0,516,269,269,269]) (by decide +kernel) (push w31 (push w2278 (push w2281 emptyBook)))
def g2283 : Family := [[1,9]]
theorem w2283 : Wins g2283 := branching (S:=[[]]) (c:=[0,9,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2284 : Family := [[1,5,9],[14,16]]
theorem w2284 : Wins g2284 := branching (S:=[g37,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w2278 emptyBook))
def g2285 : Family := [[1,5,9],[3,11,15],[14,15,16]]
theorem w2285 : Wins g2285 := branching (S:=[g528,g2278,g2283,g2251,g2284]) (c:=[0,15,0,271,0,527,0,0,0,783,0,271,0,0,271,1027,271]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2284 emptyBook)))))
def g2286 : Family := [[4,10,13],[3,11,15],[13,15,16]]
theorem w2286 : Wins g2286 := branching (S:=[g92,g733,g93,g738]) (c:=[0,0,0,15,269,0,0,0,0,0,269,15,0,527,0,781,269]) (by decide +kernel) (push w92 (push w733 (push w93 (push w738 emptyBook))))
def g2287 : Family := [[1,5,9],[4,10,13],[13,14,16]]
theorem w2287 : Wins g2287 := branching (S:=[g528,g2278,g2283,g2251,g2284]) (c:=[0,13,0,0,269,525,0,0,0,781,269,0,0,1028,269,0,269]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2284 emptyBook)))))
def g2288 : Family := [[4,10,13],[3,11,15],[13,14,15]]
theorem w2288 : Wins g2288 := branching (S:=[g92,g733,g93,g738]) (c:=[0,0,0,15,269,0,0,0,0,0,269,15,0,527,269,781,0]) (by decide +kernel) (push w92 (push w733 (push w93 (push w738 emptyBook))))
def g2289 : Family := [[1,3,4],[1,5,9],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2289 : Wins g2289 := branching (S:=[g2264,g94,g2276,g2277,g2280,g2282,g2285,g2286,g2287,g2288]) (c:=[0,3,0,257,513,769,0,0,0,769,1028,1283,0,1540,1793,2051,2305]) (by decide +kernel) (push w2264 (push w94 (push w2276 (push w2277 (push w2280 (push w2282 (push w2285 (push w2286 (push w2287 (push w2288 emptyBook))))))))))
def g2290 : Family := [[1,5,9],[11,15],[13,14,15,16]]
theorem w2290 : Wins g2290 := branching (S:=[g528,g2283,g2251,g2278,g2279]) (c:=[0,15,0,0,0,271,0,0,0,527,0,783,0,783,783,1035,783]) (by decide +kernel) (push w528 (push w2283 (push w2251 (push w2278 (push w2279 emptyBook)))))
def g2291 : Family := [[1,2,4],[1,5,9],[4,10,13]]
theorem w2291 : Wins g2291 := branching (S:=[g528,g92,g117,g2278]) (c:=[0,4,257,0,513,257,0,0,0,257,772,0,0,772,0,0,0]) (by decide +kernel) (push w528 (push w92 (push w117 (push w2278 emptyBook))))
def g2292 : Family := [[1,5,9],[11,15],[14,15,16]]
theorem w2292 : Wins g2292 := branching (S:=[g528,g2283,g2251,g2278,g2284]) (c:=[0,15,0,0,0,271,0,0,0,527,0,783,0,0,783,1035,783]) (by decide +kernel) (push w528 (push w2283 (push w2251 (push w2278 (push w2284 emptyBook)))))
def g2293 : Family := [[1,2,4],[1,5,9]]
theorem w2293 : Wins g2293 := branching (S:=[g528,[]]) (c:=[0,2,257,0,257,257,0,0,0,257,0,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push noGoals emptyBook))
def g2294 : Family := [[1,2,4],[1,5,9],[4,10,13],[13,14,16]]
theorem w2294 : Wins g2294 := branching (S:=[g2265,g38,g119,g2279,g2284,g2293]) (c:=[0,4,257,0,513,257,0,0,0,257,772,0,0,1028,1293,0,1293]) (by decide +kernel) (push w2265 (push w38 (push w119 (push w2279 (push w2284 (push w2293 emptyBook))))))
def g2295 : Family := [[1,2,4],[1,5,9],[4,10,13],[11,15],[13,14,15,16]]
theorem w2295 : Wins g2295 := branching (S:=[g2266,g94,g120,g2290,g2291,g2292,g2294]) (c:=[0,4,257,0,513,257,0,0,0,257,772,1039,0,1284,1039,1547,1039]) (by decide +kernel) (push w2266 (push w94 (push w120 (push w2290 (push w2291 (push w2292 (push w2294 emptyBook)))))))
def g2296 : Family := [[1,2,3],[1,5,9],[3,11,15]]
theorem w2296 : Wins g2296 := branching (S:=[g528,g733,g91,g2278]) (c:=[0,3,257,513,0,257,0,0,0,257,0,771,0,0,0,771,0]) (by decide +kernel) (push w528 (push w733 (push w91 (push w2278 emptyBook))))
def g2297 : Family := [[1,5,9],[10,13],[13,14,15,16]]
theorem w2297 : Wins g2297 := branching (S:=[g528,g2283,g2251,g2278,g2281]) (c:=[0,13,0,0,0,269,0,0,0,525,781,0,0,1034,781,781,781]) (by decide +kernel) (push w528 (push w2283 (push w2251 (push w2278 (push w2281 emptyBook)))))
def g2298 : Family := [[1,2,3],[1,5,9]]
theorem w2298 : Wins g2298 := branching (S:=[g528,[]]) (c:=[0,2,257,257,0,257,0,0,0,257,0,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push noGoals emptyBook))
def g2299 : Family := [[1,2,3],[1,5,9],[3,11,15],[14,15,16]]
theorem w2299 : Wins g2299 := branching (S:=[g2263,g746,g118,g2281,g2298,g2284]) (c:=[0,3,257,513,0,257,0,0,0,257,0,771,0,0,1039,1283,1039]) (by decide +kernel) (push w2263 (push w746 (push w118 (push w2281 (push w2298 (push w2284 emptyBook))))))
def g2300 : Family := [[1,5,9],[10,13],[13,14,16]]
theorem w2300 : Wins g2300 := branching (S:=[g528,g2283,g2251,g2278,g2284]) (c:=[0,13,0,0,0,269,0,0,0,525,781,0,0,1034,781,0,781]) (by decide +kernel) (push w528 (push w2283 (push w2251 (push w2278 (push w2284 emptyBook)))))
def g2301 : Family := [[1,2,3],[1,5,9],[10,13],[3,11,15],[13,14,15,16]]
theorem w2301 : Wins g2301 := branching (S:=[g2267,g2276,g120,g2296,g2297,g2299,g2300]) (c:=[0,3,257,513,0,257,0,0,0,257,781,1027,0,1290,781,1539,781]) (by decide +kernel) (push w2267 (push w2276 (push w120 (push w2296 (push w2297 (push w2299 (push w2300 emptyBook)))))))
def g2302 : Family := [[4,10,13],[3,15],[13,14,15,16]]
theorem w2302 : Wins g2302 := branching (S:=[g92,g847,g93,g38]) (c:=[0,0,0,15,269,0,0,0,0,0,269,0,0,527,15,771,15]) (by decide +kernel) (push w92 (push w847 (push w93 (push w38 emptyBook))))
def g2303 : Family := [[4,10],[3,11,15],[14,15,16]]
theorem w2303 : Wins g2303 := branching (S:=[g93,g746,g1222]) (c:=[0,0,0,15,266,0,0,0,0,0,260,15,0,0,15,515,15]) (by decide +kernel) (push w93 (push w746 (push w1222 emptyBook)))
def g2304 : Family := [[4,10,13],[3,11],[13,14,16]]
theorem w2304 : Wins g2304 := branching (S:=[g38,g738,g1222]) (c:=[0,0,0,11,269,0,0,0,0,0,269,3,0,515,269,0,269]) (by decide +kernel) (push w38 (push w738 (push w1222 emptyBook)))
def g2305 : Family := [[1,2,3,4],[1,9],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2305 : Wins g2305 := branching (S:=[g2268,g2277,g94,g2276,g2133,g2302,g2303,g2286,g2304,g2288]) (c:=[0,9,257,513,769,0,0,0,0,257,1025,1281,0,1537,1793,2049,2305]) (by decide +kernel) (push w2268 (push w2277 (push w94 (push w2276 (push w2133 (push w2302 (push w2303 (push w2286 (push w2304 (push w2288 emptyBook))))))))))
def g2306 : Family := [[1,2,3,4],[1,5],[4,10,13],[3,11,15],[13,14,15,16]]
theorem w2306 : Wins g2306 := branching (S:=[g2268,g2277,g94,g2276,g2133,g2302,g2303,g2286,g2304,g2288]) (c:=[0,5,257,513,769,257,0,0,0,0,1025,1281,0,1537,1793,2049,2305]) (by decide +kernel) (push w2268 (push w2277 (push w94 (push w2276 (push w2133 (push w2302 (push w2303 (push w2286 (push w2304 (push w2288 emptyBook))))))))))
def g2307 : Family := [[1,5,9],[4,13],[13,14,15,16]]
theorem w2307 : Wins g2307 := branching (S:=[g528,g2278,g2283,g2251,g2281]) (c:=[0,13,0,0,269,525,0,0,0,781,0,0,0,1028,269,269,269]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2281 emptyBook)))))
def g2308 : Family := [[1,2,3,4],[1,5,9],[3,11,15]]
theorem w2308 : Wins g2308 := branching (S:=[g528,g733,g91,g2278]) (c:=[0,3,257,513,257,257,0,0,0,257,0,771,0,0,0,771,0]) (by decide +kernel) (push w528 (push w733 (push w91 (push w2278 emptyBook))))
def g2309 : Family := [[1,2,3,4],[1,5,9],[3,11]]
theorem w2309 : Wins g2309 := branching (S:=[g528,g2278,g2293,g738]) (c:=[0,3,259,523,259,769,0,0,0,769,0,259,0,0,0,0,0]) (by decide +kernel) (push w528 (push w2278 (push w2293 (push w738 emptyBook))))
def g2310 : Family := [[1,2,3,4],[1,5,9],[4,13],[3,11,15],[13,14,15,16]]
theorem w2310 : Wins g2310 := branching (S:=[g2269,g2280,g2290,g2296,g2133,g2307,g2285,g2308,g2309]) (c:=[0,4,260,516,781,1025,0,0,0,1025,0,1283,0,1540,1805,2061,1805]) (by decide +kernel) (push w2269 (push w2280 (push w2290 (push w2296 (push w2133 (push w2307 (push w2285 (push w2308 (push w2309 emptyBook)))))))))
def g2311 : Family := [[1,2,3,4],[1,5,9],[4,10]]
theorem w2311 : Wins g2311 := branching (S:=[g528,g2278,g2298,g93]) (c:=[0,4,260,260,522,769,0,0,0,769,260,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w2278 (push w2298 (push w93 emptyBook))))
def g2312 : Family := [[1,2,3,4],[1,5,9],[4,10,13]]
theorem w2312 : Wins g2312 := branching (S:=[g528,g92,g117,g2278]) (c:=[0,4,257,257,513,257,0,0,0,257,772,0,0,772,0,0,0]) (by decide +kernel) (push w528 (push w92 (push w117 (push w2278 emptyBook))))
def g2313 : Family := [[1,2,3,4],[1,5,9],[4,10,13],[3,15],[13,14,15,16]]
theorem w2313 : Wins g2313 := branching (S:=[g2264,g2282,g2291,g2297,g2302,g2307,g2311,g2312,g2287]) (c:=[0,3,259,527,771,1025,0,0,0,1025,1283,0,0,1551,1807,2051,1807]) (by decide +kernel) (push w2264 (push w2282 (push w2291 (push w2297 (push w2302 (push w2307 (push w2311 (push w2312 (push w2287 emptyBook)))))))))
def g2314 : Family := [[10,11],[3,11,15],[13,14,15,16]]
theorem w2314 : Wins g2314 := branching (S:=[g3,g751,g5,g6,g7,g0]) (c:=[0,0,0,11,0,0,0,0,0,0,11,266,0,523,779,1035,1291]) (by decide +kernel) (push w3 (push w751 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2315 : Family := [[5,9],[9,10,11],[3,11,15],[13,14,15,16]]
theorem w2315 : Wins g2315 := branching (S:=[g106,g745,g2314,g751,g746,g747,g748,g749]) (c:=[0,0,0,9,0,265,0,0,0,517,265,777,0,1033,1289,1545,1801]) (by decide +kernel) (push w106 (push w745 (push w2314 (push w751 (push w746 (push w747 (push w748 (push w749 emptyBook))))))))
def g2316 : Family := [[1,5],[13,14,15,16]]
theorem w2316 : Wins g2316 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,257,513,769,1025]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g2317 : Family := [[1,5,9],[13,14,15,16]]
theorem w2317 : Wins g2317 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,257,513,769,1025]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g2318 : Family := [[1,5,9],[9,10]]
theorem w2318 : Wins g2318 := branching (S:=[[],g2251]) (c:=[0,9,0,0,0,9,0,0,0,266,9,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w2251 emptyBook))
def g2319 : Family := [[1,5,9],[13,15,16]]
theorem w2319 : Wins g2319 := branching (S:=[g6,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w2278 emptyBook))
def g2320 : Family := [[1,5,9],[13,14,15]]
theorem w2320 : Wins g2320 := branching (S:=[g0,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w2278 emptyBook))
def g2321 : Family := [[1,5,9],[9,10,11],[11,15],[13,14,15,16]]
theorem w2321 : Wins g2321 := branching (S:=[g106,g2316,g2317,g2318,g2281,g2319,g2279,g2320]) (c:=[0,9,0,0,0,9,0,0,0,267,523,783,0,1035,1291,1547,1803]) (by decide +kernel) (push w106 (push w2316 (push w2317 (push w2318 (push w2281 (push w2319 (push w2279 (push w2320 emptyBook))))))))
def g2322 : Family := [[1,5,9],[11,15]]
theorem w2322 : Wins g2322 := branching (S:=[g91,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w2278 emptyBook))
def g2323 : Family := [[1,5],[3,11,15]]
theorem w2323 : Wins g2323 := branching (S:=[g733,g91,g847,g738]) (c:=[0,5,0,257,0,1,0,0,0,0,0,513,0,0,0,769,0]) (by decide +kernel) (push w733 (push w91 (push w847 (push w738 emptyBook))))
def g2324 : Family := [[1,5,9],[9,11],[3,11,15]]
theorem w2324 : Wins g2324 := branching (S:=[g733,g2278,g2251,g847]) (c:=[0,9,0,267,0,9,0,0,0,523,0,777,0,0,0,267,0]) (by decide +kernel) (push w733 (push w2278 (push w2251 (push w847 emptyBook))))
def g2325 : Family := [[1,5,9],[3,15]]
theorem w2325 : Wins g2325 := branching (S:=[g528,g2278,g847]) (c:=[0,3,0,271,0,513,0,0,0,513,0,0,0,0,0,259,0]) (by decide +kernel) (push w528 (push w2278 (push w847 emptyBook)))
def g2326 : Family := [[1,5,9],[3,11,15]]
theorem w2326 : Wins g2326 := branching (S:=[g733,g2278]) (c:=[0,5,0,267,0,1,0,0,0,1,0,259,0,0,0,259,0]) (by decide +kernel) (push w733 (push w2278 emptyBook))
def g2327 : Family := [[1,5,9],[3,11]]
theorem w2327 : Wins g2327 := branching (S:=[g528,g2278,g738]) (c:=[0,3,0,267,0,513,0,0,0,513,0,259,0,0,0,0,0]) (by decide +kernel) (push w528 (push w2278 (push w738 emptyBook)))
def g2328 : Family := [[1,5,9],[9,10,11],[10,13],[3,11,15]]
theorem w2328 : Wins g2328 := branching (S:=[g788,g2322,g2323,g2324,g2325,g2326,g2327]) (c:=[0,9,0,266,0,9,0,0,0,522,781,1034,0,1290,0,1546,0]) (by decide +kernel) (push w788 (push w2322 (push w2323 (push w2324 (push w2325 (push w2326 (push w2327 emptyBook)))))))
def g2329 : Family := [[1,9],[9,10,11],[3,11,15],[13,14,15,16]]
theorem w2329 : Wins g2329 := branching (S:=[g745,g106,g2314,g751,g746,g747,g748,g749]) (c:=[0,9,0,265,0,0,0,0,0,513,9,777,0,1033,1289,1545,1801]) (by decide +kernel) (push w745 (push w106 (push w2314 (push w751 (push w746 (push w747 (push w748 (push w749 emptyBook))))))))
def g2330 : Family := [[1,5],[13,14,16]]
theorem w2330 : Wins g2330 := branching (S:=[g7,g37,g112,g14]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,257,513,0,769]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g2331 : Family := [[1,5],[3,15],[13,14,15,16]]
theorem w2331 : Wins g2331 := branching (S:=[g751,g2251,g2330]) (c:=[0,5,0,271,0,1,0,0,0,0,0,0,0,271,271,515,271]) (by decide +kernel) (push w751 (push w2251 (push w2330 emptyBook)))
def g2332 : Family := [[1,5],[14,15,16]]
theorem w2332 : Wins g2332 := branching (S:=[g5,g35,g37,g10]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,0,257,513,769]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g2333 : Family := [[1,5],[13,15,16]]
theorem w2333 : Wins g2333 := branching (S:=[g6,g35,g112,g12]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,257,0,513,769]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g2334 : Family := [[1,5],[13,14,15]]
theorem w2334 : Wins g2334 := branching (S:=[g0,g10,g12,g14]) (c:=[0,5,0,0,0,1,0,0,0,0,0,0,0,257,513,769,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g2335 : Family := [[1,5],[10,11],[3,11,15],[13,14,15,16]]
theorem w2335 : Wins g2335 := branching (S:=[g2314,g2316,g2331,g2332,g2333,g2330,g2334]) (c:=[0,5,0,267,0,1,0,0,0,0,267,522,0,779,1035,1291,1547]) (by decide +kernel) (push w2314 (push w2316 (push w2331 (push w2332 (push w2333 (push w2330 (push w2334 emptyBook)))))))
def g2336 : Family := [[1,5,9],[9,11],[3,11,15],[13,14,15,16]]
theorem w2336 : Wins g2336 := branching (S:=[g745,g2317,g2316,g751,g746,g747,g2279,g749]) (c:=[0,9,0,267,0,9,0,0,0,523,0,777,0,1033,1289,1547,1801]) (by decide +kernel) (push w745 (push w2317 (push w2316 (push w751 (push w746 (push w747 (push w2279 (push w749 emptyBook))))))))
def g2337 : Family := [[3,15],[13,15,16]]
theorem w2337 : Wins g2337 := branching (S:=[[],g112]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,0,15,0,259,15]) (by decide +kernel) (push noGoals (push w112 emptyBook))
def g2338 : Family := [[1,5,9],[9,10],[13,14,16]]
theorem w2338 : Wins g2338 := branching (S:=[g7,g2330,g37,g112,g14]) (c:=[0,9,0,0,0,9,0,0,0,266,9,0,0,521,777,0,1033]) (by decide +kernel) (push w7 (push w2330 (push w37 (push w112 (push w14 emptyBook)))))
def g2339 : Family := [[1,5,9],[9,10],[3,15],[13,14,15,16]]
theorem w2339 : Wins g2339 := branching (S:=[g751,g2318,g2331,g835,g2337,g2338,g887]) (c:=[0,9,0,271,0,9,0,0,0,522,9,0,0,777,1033,1283,1545]) (by decide +kernel) (push w751 (push w2318 (push w2331 (push w835 (push w2337 (push w2338 (push w887 emptyBook)))))))
def g2340 : Family := [[1,5,9],[9,10,11]]
theorem w2340 : Wins g2340 := branching (S:=[[],g452]) (c:=[0,9,0,0,0,9,0,0,0,257,9,9,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g2341 : Family := [[1,5,9],[9,10,11],[3,11,15],[14,15,16]]
theorem w2341 : Wins g2341 := branching (S:=[g746,g2281,g2332,g835,g2340,g2284]) (c:=[0,9,0,267,0,9,0,0,0,523,9,777,0,0,1039,1291,1039]) (by decide +kernel) (push w746 (push w2281 (push w2332 (push w835 (push w2340 (push w2284 emptyBook))))))
def g2342 : Family := [[1,5,9],[13,16]]
theorem w2342 : Wins g2342 := branching (S:=[g112,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,272,0,0,269]) (by decide +kernel) (push w112 (push w2278 emptyBook))
def g2343 : Family := [[1,5,9],[9,10,11],[3,11,15],[13,15,16]]
theorem w2343 : Wins g2343 := branching (S:=[g747,g2319,g2333,g2337,g2340,g2342]) (c:=[0,9,0,267,0,9,0,0,0,523,9,777,0,1039,0,1291,1039]) (by decide +kernel) (push w747 (push w2319 (push w2333 (push w2337 (push w2340 (push w2342 emptyBook))))))
def g2344 : Family := [[1,5,9],[13,14]]
theorem w2344 : Wins g2344 := branching (S:=[g14,g2278]) (c:=[0,5,0,0,0,1,0,0,0,1,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w2278 emptyBook))
def g2345 : Family := [[1,5,9],[9,10,11],[3,11],[13,14,16]]
theorem w2345 : Wins g2345 := branching (S:=[g748,g2279,g2330,g2338,g2284,g2342,g2344]) (c:=[0,9,0,267,0,9,0,0,0,523,267,771,0,1035,1291,0,1547]) (by decide +kernel) (push w748 (push w2279 (push w2330 (push w2338 (push w2284 (push w2342 (push w2344 emptyBook)))))))
def g2346 : Family := [[1,5,9],[9,10,11],[3,11,15],[13,14,15]]
theorem w2346 : Wins g2346 := branching (S:=[g749,g2320,g2334,g887,g2340,g2344]) (c:=[0,9,0,267,0,9,0,0,0,523,9,777,0,1039,1039,1291,0]) (by decide +kernel) (push w749 (push w2320 (push w2334 (push w887 (push w2340 (push w2344 emptyBook))))))
def g2347 : Family := [[1,5,9],[9,10,11],[4,10,13],[3,11,15],[4,16],[13,14,15,16]]
theorem w2347 : Wins g2347 := branching (S:=[g2315,g2321,g2328,g2329,g2335,g2336,g2339,g2341,g2343,g2345,g2346]) (c:=[0,4,0,260,528,772,0,0,0,1028,1284,1540,0,1796,2052,2308,2564]) (by decide +kernel) (push w2315 (push w2321 (push w2328 (push w2329 (push w2335 (push w2336 (push w2339 (push w2341 (push w2343 (push w2345 (push w2346 emptyBook)))))))))))
def g2348 : Family := [[1,5,9],[2,12],[9,10,11,12]]
theorem w2348 : Wins g2348 := branching (S:=[g137,g2278,g2251,g2340]) (c:=[0,9,268,0,0,9,0,0,0,524,268,268,770,0,0,0,0]) (by decide +kernel) (push w137 (push w2278 (push w2251 (push w2340 emptyBook))))
def g2349 : Family := [[1,5],[3,11,15],[14,15,16]]
theorem w2349 : Wins g2349 := branching (S:=[g746,g2251,g758]) (c:=[0,5,0,271,0,1,0,0,0,0,0,271,0,0,271,513,271]) (by decide +kernel) (push w746 (push w2251 (push w758 emptyBook)))
def g2350 : Family := [[1,5,9],[3,15],[14,15,16]]
theorem w2350 : Wins g2350 := branching (S:=[g528,g2278,g2283,g2251,g2284]) (c:=[0,15,0,271,0,527,0,0,0,783,0,0,0,0,271,1027,271]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2284 emptyBook)))))
def g2351 : Family := [[1,5,9],[2,12]]
theorem w2351 : Wins g2351 := branching (S:=[g528,g2278,g137]) (c:=[0,2,268,0,0,513,0,0,0,513,0,0,258,0,0,0,0]) (by decide +kernel) (push w528 (push w2278 (push w137 emptyBook)))
def g2352 : Family := [[1,5,9],[2,12],[14,16]]
theorem w2352 : Wins g2352 := branching (S:=[g2270,g2284,g916,g2351]) (c:=[0,2,268,0,0,513,0,0,0,513,0,0,258,0,784,0,782]) (by decide +kernel) (push w2270 (push w2284 (push w916 (push w2351 emptyBook))))
def g2353 : Family := [[1,5,9],[2,12],[9,10,11,12],[3,11,15],[14,15,16]]
theorem w2353 : Wins g2353 := branching (S:=[g873,g2285,g2348,g2349,g2350,g2341,g2352]) (c:=[0,9,268,527,0,9,0,0,0,780,268,1036,1282,0,527,1547,527]) (by decide +kernel) (push w873 (push w2285 (push w2348 (push w2349 (push w2350 (push w2341 (push w2352 emptyBook)))))))
def g2354 : Family := [[1,2,3,4],[1,5,9],[4,10,13],[3,11,15],[13,15,16]]
theorem w2354 : Wins g2354 := branching (S:=[g2273,g2286,g2291,g2296,g2308,g2312,g2311,g2309]) (c:=[0,3,257,527,781,257,0,0,0,257,1037,1295,0,1551,0,1805,1037]) (by decide +kernel) (push w2273 (push w2286 (push w2291 (push w2296 (push w2308 (push w2312 (push w2311 (push w2309 emptyBook))))))))
def g2355 : Family := [[1,5,9],[4,10]]
theorem w2355 : Wins g2355 := branching (S:=[g528,g2278,g93]) (c:=[0,4,0,0,266,513,0,0,0,513,260,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w2278 (push w93 emptyBook)))
def g2356 : Family := [[1,5,9],[4,10],[14,16]]
theorem w2356 : Wins g2356 := branching (S:=[g2270,g2284,g1222,g2355]) (c:=[0,4,0,0,266,513,0,0,0,513,260,0,0,0,784,0,782]) (by decide +kernel) (push w2270 (push w2284 (push w1222 (push w2355 emptyBook))))
def g2357 : Family := [[1,2,3,4],[1,5,9],[4,10,13],[3,11],[13,14,16]]
theorem w2357 : Wins g2357 := branching (S:=[g2274,g2287,g2294,g2300,g2304,g2309,g2356]) (c:=[0,3,259,523,771,1025,0,0,0,1025,1293,259,0,1539,1293,0,1293]) (by decide +kernel) (push w2274 (push w2287 (push w2294 (push w2300 (push w2304 (push w2309 (push w2356 emptyBook)))))))
def g2358 : Family := [[1,2,3,4],[1,5,9],[4,10,13],[3,11,15],[13,14,15]]
theorem w2358 : Wins g2358 := branching (S:=[g1176,g2288,g2291,g2296,g2308,g2312,g2311,g2309]) (c:=[0,3,257,527,781,257,0,0,0,257,1037,1295,0,1551,1037,1805,0]) (by decide +kernel) (push w1176 (push w2288 (push w2291 (push w2296 (push w2308 (push w2312 (push w2311 (push w2309 emptyBook))))))))
def g2359 : Family := [[1,2,3,4],[1,5,9],[2,12],[9,10,11,12],[4,10,13],[3,11,15],[4,12,16],[13,14,15,16]]
theorem w2359 : Wins g2359 := branching (S:=[g2275,g2289,g2295,g2301,g2305,g2306,g2310,g2313,g2347,g2353,g2354,g2357,g2358]) (c:=[0,12,268,524,780,1036,0,0,0,1292,1548,1804,2050,2308,2572,2828,3084]) (by decide +kernel) (push w2275 (push w2289 (push w2295 (push w2301 (push w2305 (push w2306 (push w2310 (push w2313 (push w2347 (push w2353 (push w2354 (push w2357 (push w2358 emptyBook)))))))))))))
def g2360 : Family := [[3,7,11,15],[13,14,15,16]]
theorem w2360 : Wins g2360 := branching (S:=[[],g7]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,15,15,259,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g2361 : Family := [[3,7,11,15],[14,15,16]]
theorem w2361 : Wins g2361 := branching (S:=[[],g1063]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,0,15,270,15]) (by decide +kernel) (push noGoals (push w1063 emptyBook))
def g2362 : Family := [[3,4],[4,7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2362 : Wins g2362 := branching (S:=[g964,g201,g31,g2360,g331,g2361,g333,g334,g79]) (c:=[0,0,0,4,259,0,0,515,0,0,772,1027,0,1284,1539,1795,2051]) (by decide +kernel) (push w964 (push w201 (push w31 (push w2360 (push w331 (push w2361 (push w333 (push w334 (push w79 emptyBook)))))))))
def g2363 : Family := [[7,10],[14,15,16]]
theorem w2363 : Wins g2363 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,10,0,0,7,0,0,0,263,519,775]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g2364 : Family := [[2,3],[7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2364 : Wins g2364 := branching (S:=[g201,g967,g202,g52,g2363,g204,g205,g206]) (c:=[0,0,3,258,0,0,0,515,0,0,771,3,0,1027,1283,1539,1795]) (by decide +kernel) (push w201 (push w967 (push w202 (push w52 (push w2363 (push w204 (push w205 (push w206 emptyBook))))))))
def g2365 : Family := [[3,7,11,15],[13,15,16]]
theorem w2365 : Wins g2365 := branching (S:=[[],g1063]) (c:=[0,0,0,15,0,0,0,15,0,0,0,15,0,15,0,269,15]) (by decide +kernel) (push noGoals (push w1063 emptyBook))
def g2366 : Family := [[2,3,4],[4,7,13],[3,7,11,15],[13,14,15,16]]
theorem w2366 : Wins g2366 := branching (S:=[g2360,g964,g52,g745,g53,g2361,g2365,g59,g1064]) (c:=[0,0,4,260,515,0,0,772,0,0,0,1027,0,1284,1540,1795,2052]) (by decide +kernel) (push w2360 (push w964 (push w52 (push w745 (push w53 (push w2361 (push w2365 (push w59 (push w1064 emptyBook)))))))))
def g2367 : Family := [[2,3,4],[4,7,10,13],[3,7,15],[13,14,15,16]]
theorem w2367 : Wins g2367 := branching (S:=[g331,g988,g201,g31,g53,g332,g333,g334,g79]) (c:=[0,0,3,260,515,0,0,771,0,0,1027,0,0,1283,1539,1795,2051]) (by decide +kernel) (push w331 (push w988 (push w201 (push w31 (push w53 (push w332 (push w333 (push w334 (push w79 emptyBook)))))))))
def g2368 : Family := [[2,7],[3,7,15],[13,14,15,16]]
theorem w2368 : Wins g2368 := branching (S:=[g3,g751,g5,g6,g7,g0]) (c:=[0,0,7,7,0,0,0,258,0,0,0,0,0,519,775,1031,1287]) (by decide +kernel) (push w3 (push w751 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2369 : Family := [[2,7],[10,11],[3,7,11,15],[13,14,15,16]]
theorem w2369 : Wins g2369 := branching (S:=[g142,g2314,g989,g2368,g1010,g1014,g1018,g419]) (c:=[0,0,7,7,0,0,0,258,0,0,523,778,0,1031,1287,1543,1799]) (by decide +kernel) (push w142 (push w2314 (push w989 (push w2368 (push w1010 (push w1014 (push w1018 (push w419 emptyBook))))))))
def g2370 : Family := [[3,7,15],[14,15,16]]
theorem w2370 : Wins g2370 := branching (S:=[[],g37]) (c:=[0,0,0,15,0,0,0,15,0,0,0,0,0,0,15,259,15]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g2371 : Family := [[2,7,12],[10,11,12],[3,7,11,15],[14,15,16]]
theorem w2371 : Wins g2371 := branching (S:=[g2361,g144,g746,g2370,g1010,g1011,g1012]) (c:=[0,0,12,263,0,0,0,524,0,0,12,780,1031,0,1295,1543,1295]) (by decide +kernel) (push w2361 (push w144 (push w746 (push w2370 (push w1010 (push w1011 (push w1012 emptyBook)))))))
def g2372 : Family := [[7,11,15],[13,15,16]]
theorem w2372 : Wins g2372 := branching (S:=[[],g112]) (c:=[0,0,0,0,0,0,0,15,0,0,0,15,0,15,0,263,15]) (by decide +kernel) (push noGoals (push w112 emptyBook))
def g2373 : Family := [[2,3,4],[4,7,10,13],[3,7,11,15],[13,15,16]]
theorem w2373 : Wins g2373 := branching (S:=[g333,g2372,g204,g36,g2365,g1071,g1073,g1072]) (c:=[0,0,3,260,515,0,0,771,0,0,1028,3,0,1295,0,1549,1805]) (by decide +kernel) (push w333 (push w2372 (push w204 (push w36 (push w2365 (push w1071 (push w1073 (push w1072 emptyBook))))))))
def g2374 : Family := [[7,11],[13,14,16]]
theorem w2374 : Wins g2374 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,11,0,0,0,7,0,263,519,0,775]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g2375 : Family := [[4,7,10],[14,16]]
theorem w2375 : Wins g2375 := branching (S:=[g37,g78]) (c:=[0,0,0,0,7,0,0,4,0,0,4,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w78 emptyBook))
def g2376 : Family := [[2,3,4],[4,7,10,13],[3,7,11],[13,14,16]]
theorem w2376 : Wins g2376 := branching (S:=[g334,g2374,g205,g38,g59,g2375,g1073]) (c:=[0,0,3,260,515,0,0,771,0,0,1027,3,0,1283,1549,0,1549]) (by decide +kernel) (push w334 (push w2374 (push w205 (push w38 (push w59 (push w2375 (push w1073 emptyBook)))))))
def g2377 : Family := [[2,3,4],[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[4,12,16],[13,14,15,16]]
theorem w2377 : Wins g2377 := branching (S:=[g2362,g987,g2364,g2268,g2366,g2367,g2369,g2371,g2373,g2376,g1074]) (c:=[0,0,12,260,524,0,0,780,0,0,1036,1292,1540,1796,2060,2316,2572]) (by decide +kernel) (push w2362 (push w987 (push w2364 (push w2268 (push w2366 (push w2367 (push w2369 (push w2371 (push w2373 (push w2376 (push w1074 emptyBook)))))))))))
def g2378 : Family := [[7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2378 : Wins g2378 := branching (S:=[g3,g733,g5,g1167,g7]) (c:=[0,0,0,7,0,0,0,269,0,0,7,7,0,519,781,1031,781]) (by decide +kernel) (push w3 (push w733 (push w5 (push w1167 (push w7 emptyBook)))))
def g2379 : Family := [[4,7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2379 : Wins g2379 := branching (S:=[g3,g733,g5,g1167,g7]) (c:=[0,0,0,7,7,0,0,269,0,0,7,7,0,519,781,1031,781]) (by decide +kernel) (push w3 (push w733 (push w5 (push w1167 (push w7 emptyBook)))))
def g2380 : Family := [[4,7,13],[3,7,11,15],[13,14,15,16]]
theorem w2380 : Wins g2380 := branching (S:=[g3,g733,g5,g1167,g7]) (c:=[0,0,0,7,7,0,0,269,0,0,0,7,0,519,781,1031,781]) (by decide +kernel) (push w3 (push w733 (push w5 (push w1167 (push w7 emptyBook)))))
def g2381 : Family := [[4,7,10,13],[3,7,15],[13,14,15,16]]
theorem w2381 : Wins g2381 := branching (S:=[g3,g92,g5,g109,g7]) (c:=[0,0,0,7,7,0,0,271,0,0,7,0,0,519,783,1031,783]) (by decide +kernel) (push w3 (push w92 (push w5 (push w109 (push w7 emptyBook)))))
def g2382 : Family := [[4,7,10],[3,7,11,15],[14,15,16]]
theorem w2382 : Wins g2382 := branching (S:=[g5,g93,g78,g37]) (c:=[0,0,0,7,7,0,0,271,0,0,7,7,0,0,527,775,527]) (by decide +kernel) (push w5 (push w93 (push w78 (push w37 emptyBook))))
def g2383 : Family := [[4,7,10,13],[3,7,11,15],[13,15,16]]
theorem w2383 : Wins g2383 := branching (S:=[g109,g1167,g733,g78,g1063]) (c:=[0,0,0,15,269,0,0,525,0,0,269,15,0,783,0,1037,269]) (by decide +kernel) (push w109 (push w1167 (push w733 (push w78 (push w1063 emptyBook)))))
def g2384 : Family := [[4,7,10,13],[3,7,11],[13,14,16]]
theorem w2384 : Wins g2384 := branching (S:=[g7,g738,g37,g1063]) (c:=[0,0,0,7,7,0,0,269,0,0,7,7,0,519,781,0,781]) (by decide +kernel) (push w7 (push w738 (push w37 (push w1063 emptyBook))))
def g2385 : Family := [[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2385 : Wins g2385 := branching (S:=[g109,g1167,g733,g78,g1063]) (c:=[0,0,0,15,269,0,0,525,0,0,269,15,0,783,269,1037,0]) (by decide +kernel) (push w109 (push w1167 (push w733 (push w78 (push w1063 emptyBook)))))
def g2386 : Family := [[1,3,4],[1,5],[4,7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2386 : Wins g2386 := branching (S:=[g2362,g110,g2378,g2379,g2277,g2380,g2381,g2382,g2383,g2384,g2385]) (c:=[0,5,0,257,513,769,0,1025,0,0,1281,1537,0,1793,2049,2305,2561]) (by decide +kernel) (push w2362 (push w110 (push w2378 (push w2379 (push w2277 (push w2380 (push w2381 (push w2382 (push w2383 (push w2384 (push w2385 emptyBook)))))))))))
def g2387 : Family := [[7,11,15],[14,15,16]]
theorem w2387 : Wins g2387 := branching (S:=[[],g37]) (c:=[0,0,0,0,0,0,0,15,0,0,0,15,0,0,15,263,15]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g2388 : Family := [[2,4],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w2388 : Wins g2388 := branching (S:=[g964,g967,g106,g988,g2387,g2372,g2374,g972]) (c:=[0,0,4,0,258,0,0,516,0,0,4,772,0,1028,1284,1540,1796]) (by decide +kernel) (push w964 (push w967 (push w106 (push w988 (push w2387 (push w2372 (push w2374 (push w972 emptyBook))))))))
def g2389 : Family := [[4,7,10],[7,11,15],[14,15,16]]
theorem w2389 : Wins g2389 := branching (S:=[g5,g93,g78,g37]) (c:=[0,0,0,0,7,0,0,271,0,0,7,7,0,0,527,775,527]) (by decide +kernel) (push w5 (push w93 (push w78 (push w37 emptyBook))))
def g2390 : Family := [[4,7,10,13],[7,11],[13,14,16]]
theorem w2390 : Wins g2390 := branching (S:=[g7,g38,g37,g112,g14]) (c:=[0,0,0,0,7,0,0,267,0,0,7,7,0,519,775,0,1031]) (by decide +kernel) (push w7 (push w38 (push w37 (push w112 (push w14 emptyBook)))))
def g2391 : Family := [[1,2,4],[1,5],[4,7,10,13],[7,11,15],[13,14,15,16]]
theorem w2391 : Wins g2391 := branching (S:=[g2388,g110,g967,g94,g108,g1589,g2389,g113,g2390,g115]) (c:=[0,5,257,0,513,257,0,769,0,0,1025,1281,0,1537,1793,2049,2305]) (by decide +kernel) (push w2388 (push w110 (push w967 (push w94 (push w108 (push w1589 (push w2389 (push w113 (push w2390 (push w115 emptyBook))))))))))
def g2392 : Family := [[7,13],[3,7,11,15],[13,14,15,16]]
theorem w2392 : Wins g2392 := branching (S:=[g3,g733,g5,g1167,g7]) (c:=[0,0,0,7,0,0,0,269,0,0,0,7,0,519,781,1031,781]) (by decide +kernel) (push w3 (push w733 (push w5 (push w1167 (push w7 emptyBook)))))
def g2393 : Family := [[7,10,13],[3,7,15],[13,14,15,16]]
theorem w2393 : Wins g2393 := branching (S:=[g3,g847,g5,g6,g7,g0]) (c:=[0,0,0,7,0,0,0,269,0,0,7,0,0,519,775,1031,1287]) (by decide +kernel) (push w3 (push w847 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2394 : Family := [[7,10],[3,7,11,15],[14,15,16]]
theorem w2394 : Wins g2394 := branching (S:=[g5,g746,g35,g37,g10]) (c:=[0,0,0,7,0,0,0,266,0,0,7,7,0,0,519,775,1031]) (by decide +kernel) (push w5 (push w746 (push w35 (push w37 (push w10 emptyBook)))))
def g2395 : Family := [[7,10,13],[3,7,11,15],[13,15,16]]
theorem w2395 : Wins g2395 := branching (S:=[g6,g733,g1167,g35,g1063]) (c:=[0,0,0,7,0,0,0,269,0,0,525,7,0,775,0,1037,525]) (by decide +kernel) (push w6 (push w733 (push w1167 (push w35 (push w1063 emptyBook)))))
def g2396 : Family := [[7,10,13],[3,7,11],[13,14,16]]
theorem w2396 : Wins g2396 := branching (S:=[g7,g738,g37,g1063]) (c:=[0,0,0,7,0,0,0,269,0,0,7,7,0,519,781,0,781]) (by decide +kernel) (push w7 (push w738 (push w37 (push w1063 emptyBook))))
def g2397 : Family := [[1,2,3],[1,5],[7,10,13],[3,7,11,15],[13,14,15,16]]
theorem w2397 : Wins g2397 := branching (S:=[g2364,g2378,g967,g2276,g2392,g2393,g2394,g2395,g2396,g1168]) (c:=[0,5,257,513,0,257,0,769,0,0,1025,1281,0,1537,1793,2049,2305]) (by decide +kernel) (push w2364 (push w2378 (push w967 (push w2276 (push w2392 (push w2393 (push w2394 (push w2395 (push w2396 (push w1168 emptyBook))))))))))
def g2398 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[4,12,16],[13,14,15,16]]
theorem w2398 : Wins g2398 := branching (S:=[g2379,g110,g2378,g2277,g2380,g2381,g1590,g2382,g2383,g2384,g2385]) (c:=[0,0,12,268,524,0,0,780,0,0,1036,1292,1543,1804,2060,2316,2572]) (by decide +kernel) (push w2379 (push w110 (push w2378 (push w2277 (push w2380 (push w2381 (push w1590 (push w2382 (push w2383 (push w2384 (push w2385 emptyBook)))))))))))
def g2399 : Family := [[4,7,13],[3,7,15],[13,14,15,16]]
theorem w2399 : Wins g2399 := branching (S:=[g3,g847,g5,g6,g7,g0]) (c:=[0,0,0,7,7,0,0,269,0,0,0,0,0,519,775,1031,1287]) (by decide +kernel) (push w3 (push w847 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
end StripBook.Higher.Jagged.Sharp
