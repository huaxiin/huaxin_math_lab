import X11
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g2400 : Family := [[4,7],[3,7,11,15],[14,15,16]]
theorem w2400 : Wins g2400 := branching (S:=[g5,g746,g35,g37,g10]) (c:=[0,0,0,7,7,0,0,260,0,0,0,7,0,0,519,775,1031]) (by decide +kernel) (push w5 (push w746 (push w35 (push w37 (push w10 emptyBook)))))
def g2401 : Family := [[4,7,13],[3,7,11,15],[13,15,16]]
theorem w2401 : Wins g2401 := branching (S:=[g6,g1167,g733,g35,g1063]) (c:=[0,0,0,7,269,0,0,525,0,0,0,7,0,775,0,1037,269]) (by decide +kernel) (push w6 (push w1167 (push w733 (push w35 (push w1063 emptyBook)))))
def g2402 : Family := [[4,7,13],[3,7,11],[13,14,16]]
theorem w2402 : Wins g2402 := branching (S:=[g7,g738,g37,g1063]) (c:=[0,0,0,7,7,0,0,269,0,0,0,7,0,519,781,0,781]) (by decide +kernel) (push w7 (push w738 (push w37 (push w1063 emptyBook))))
def g2403 : Family := [[4,7,13],[3,7,11,15],[13,14,15]]
theorem w2403 : Wins g2403 := branching (S:=[g0,g1167,g733,g10,g1063]) (c:=[0,0,0,7,269,0,0,525,0,0,0,7,0,775,269,1037,0]) (by decide +kernel) (push w0 (push w1167 (push w733 (push w10 (push w1063 emptyBook)))))
def g2404 : Family := [[1,2,3,4],[1,5],[4,7,13],[3,7,11,15],[13,14,15,16]]
theorem w2404 : Wins g2404 := branching (S:=[g2366,g2380,g108,g2392,g2133,g2399,g2400,g2401,g2402,g2403]) (c:=[0,5,257,513,769,257,0,1025,0,0,0,1281,0,1537,1793,2049,2305]) (by decide +kernel) (push w2366 (push w2380 (push w108 (push w2392 (push w2133 (push w2399 (push w2400 (push w2401 (push w2402 (push w2403 emptyBook))))))))))
def g2405 : Family := [[4,7,10],[3,7,15],[14,15,16]]
theorem w2405 : Wins g2405 := branching (S:=[g5,g93,g78,g37]) (c:=[0,0,0,7,7,0,0,271,0,0,7,0,0,0,527,775,527]) (by decide +kernel) (push w5 (push w93 (push w78 (push w37 emptyBook))))
def g2406 : Family := [[4,7,10,13],[3,7,15],[13,15,16]]
theorem w2406 : Wins g2406 := branching (S:=[g109,g6,g92,g78,g112]) (c:=[0,0,0,15,263,0,0,527,0,0,263,0,0,783,0,1031,15]) (by decide +kernel) (push w109 (push w6 (push w92 (push w78 (push w112 emptyBook)))))
def g2407 : Family := [[4,7,10,13],[3,7],[13,14,16]]
theorem w2407 : Wins g2407 := branching (S:=[g7,g38,g37,g112,g14]) (c:=[0,0,0,7,7,0,0,259,0,0,7,0,0,519,775,0,1031]) (by decide +kernel) (push w7 (push w38 (push w37 (push w112 (push w14 emptyBook)))))
def g2408 : Family := [[4,7,10,13],[3,7,15],[13,14,15]]
theorem w2408 : Wins g2408 := branching (S:=[g109,g0,g92,g78,g14]) (c:=[0,0,0,15,263,0,0,527,0,0,263,0,0,783,15,1031,0]) (by decide +kernel) (push w109 (push w0 (push w92 (push w78 (push w14 emptyBook)))))
def g2409 : Family := [[1,2,3,4],[1,5],[4,7,10,13],[3,7,15],[13,14,15,16]]
theorem w2409 : Wins g2409 := branching (S:=[g2367,g2381,g1589,g2393,g2302,g2399,g2405,g2406,g2407,g2408]) (c:=[0,5,257,513,769,257,0,1025,0,0,1281,0,0,1537,1793,2049,2305]) (by decide +kernel) (push w2367 (push w2381 (push w1589 (push w2393 (push w2302 (push w2399 (push w2405 (push w2406 (push w2407 (push w2408 emptyBook))))))))))
def g2410 : Family := [[1,5],[10,11],[13,14,15,16]]
theorem w2410 : Wins g2410 := branching (S:=[g142,g2316,g1010,g1014,g1018,g419]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,513,769,1025,1281]) (by decide +kernel) (push w142 (push w2316 (push w1010 (push w1014 (push w1018 (push w419 emptyBook))))))
def g2411 : Family := [[2,7],[14,15,16]]
theorem w2411 : Wins g2411 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,0,258,514,770]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g2412 : Family := [[2,7],[13,15,16]]
theorem w2412 : Wins g2412 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,258,0,514,770]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g2413 : Family := [[2,7],[13,14,16]]
theorem w2413 : Wins g2413 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,258,514,0,770]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g2414 : Family := [[1,5],[2,7],[13,14,15,16]]
theorem w2414 : Wins g2414 := branching (S:=[g989,g2316,g2411,g2412,g2413,g681]) (c:=[0,5,263,0,0,1,0,258,0,0,0,0,0,513,769,1025,1281]) (by decide +kernel) (push w989 (push w2316 (push w2411 (push w2412 (push w2413 (push w681 emptyBook))))))
def g2415 : Family := [[1,5],[2,7],[3,7,15],[13,14,15,16]]
theorem w2415 : Wins g2415 := branching (S:=[g2368,g2316,g2331,g2332,g2333,g2330,g2334]) (c:=[0,5,263,263,0,1,0,514,0,0,0,0,0,775,1031,1287,1543]) (by decide +kernel) (push w2368 (push w2316 (push w2331 (push w2332 (push w2333 (push w2330 (push w2334 emptyBook)))))))
def g2416 : Family := [[10,11],[15,16]]
theorem w2416 : Wins g2416 := branching (S:=[g35,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,0,0,272,271]) (by decide +kernel) (push w35 (push w452 emptyBook))
def g2417 : Family := [[10,11],[14,16]]
theorem w2417 : Wins g2417 := branching (S:=[g37,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,0,272,0,270]) (by decide +kernel) (push w37 (push w452 emptyBook))
def g2418 : Family := [[1,5],[10,11],[14,15,16]]
theorem w2418 : Wins g2418 := branching (S:=[g1010,g2332,g2416,g2417,g1081]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,0,513,769,1025]) (by decide +kernel) (push w1010 (push w2332 (push w2416 (push w2417 (push w1081 emptyBook)))))
def g2419 : Family := [[10,11],[13,16]]
theorem w2419 : Wins g2419 := branching (S:=[g112,g452]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,272,0,0,269]) (by decide +kernel) (push w112 (push w452 emptyBook))
def g2420 : Family := [[1,5],[10,11],[13,15,16]]
theorem w2420 : Wins g2420 := branching (S:=[g1014,g2333,g2416,g2419,g1082]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,513,0,769,1025]) (by decide +kernel) (push w1014 (push w2333 (push w2416 (push w2419 (push w1082 emptyBook)))))
def g2421 : Family := [[1,5],[10,11],[13,14,16]]
theorem w2421 : Wins g2421 := branching (S:=[g1018,g2330,g2417,g2419,g1083]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,513,769,0,1025]) (by decide +kernel) (push w1018 (push w2330 (push w2417 (push w2419 (push w1083 emptyBook)))))
def g2422 : Family := [[1,5],[10,11],[13,14,15]]
theorem w2422 : Wins g2422 := branching (S:=[g419,g2334,g1081,g1082,g1083]) (c:=[0,5,0,0,0,1,0,0,0,0,267,266,0,513,769,1025,0]) (by decide +kernel) (push w419 (push w2334 (push w1081 (push w1082 (push w1083 emptyBook)))))
def g2423 : Family := [[1,5],[2,7],[10,11],[3,7,11,15],[13,14,15,16]]
theorem w2423 : Wins g2423 := branching (S:=[g2369,g2410,g2335,g2414,g2415,g2418,g2420,g2421,g2422]) (c:=[0,5,263,263,0,1,0,514,0,0,779,1034,0,1287,1543,1799,2055]) (by decide +kernel) (push w2369 (push w2410 (push w2335 (push w2414 (push w2415 (push w2418 (push w2420 (push w2421 (push w2422 emptyBook)))))))))
def g2424 : Family := [[2,3,4],[4,7,10],[3,7,11,15],[14,15,16]]
theorem w2424 : Wins g2424 := branching (S:=[g2361,g2387,g2363,g746,g332,g1071,g2375]) (c:=[0,0,4,260,515,0,0,772,0,0,4,1027,0,0,1295,1539,1295]) (by decide +kernel) (push w2361 (push w2387 (push w2363 (push w746 (push w332 (push w1071 (push w2375 emptyBook)))))))
def g2425 : Family := [[4,7,10],[3,7,11]]
theorem w2425 : Wins g2425 := branching (S:=[[],g93]) (c:=[0,0,0,7,7,0,0,259,0,0,7,7,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w93 emptyBook))
def g2426 : Family := [[4,7,10],[3,7,11,15],[15,16]]
theorem w2426 : Wins g2426 := branching (S:=[g78,g35,g93,g2425]) (c:=[0,0,0,15,263,0,0,527,0,0,263,15,0,0,0,784,15]) (by decide +kernel) (push w78 (push w35 (push w93 (push w2425 emptyBook))))
def g2427 : Family := [[4,7,10],[3,7,11],[14,16]]
theorem w2427 : Wins g2427 := branching (S:=[g37,g1222,g2425]) (c:=[0,0,0,7,7,0,0,259,0,0,7,7,0,0,528,0,526]) (by decide +kernel) (push w37 (push w1222 (push w2425 emptyBook)))
def g2428 : Family := [[4,7,10],[3,7,11,15],[14,15]]
theorem w2428 : Wins g2428 := branching (S:=[g78,g10,g93,g2425]) (c:=[0,0,0,15,263,0,0,527,0,0,263,15,0,0,15,782,0]) (by decide +kernel) (push w78 (push w10 (push w93 (push w2425 emptyBook))))
def g2429 : Family := [[1,2,3,4],[1,5],[4,7,10],[3,7,11,15],[14,15,16]]
theorem w2429 : Wins g2429 := branching (S:=[g2424,g2382,g2389,g2394,g2303,g2400,g2405,g2426,g2427,g2428]) (c:=[0,5,257,513,769,257,0,1025,0,0,1281,1537,0,0,1793,2049,2305]) (by decide +kernel) (push w2424 (push w2382 (push w2389 (push w2394 (push w2303 (push w2400 (push w2405 (push w2426 (push w2427 (push w2428 emptyBook))))))))))
def g2430 : Family := [[4,7,10,13],[3,7,11],[13,16]]
theorem w2430 : Wins g2430 := branching (S:=[g112,g1063,g738,g2425]) (c:=[0,0,0,7,269,0,0,525,0,0,269,7,0,784,0,0,269]) (by decide +kernel) (push w112 (push w1063 (push w738 (push w2425 emptyBook))))
def g2431 : Family := [[4,7,10,13],[3,7,11,15],[13,15]]
theorem w2431 : Wins g2431 := branching (S:=[g109,g1167,g733,g78,g1063]) (c:=[0,0,0,15,269,0,0,525,0,0,269,15,0,783,0,1037,0]) (by decide +kernel) (push w109 (push w1167 (push w733 (push w78 (push w1063 emptyBook)))))
def g2432 : Family := [[1,2,3,4],[1,5],[4,7,10,13],[3,7,11,15],[13,15,16]]
theorem w2432 : Wins g2432 := branching (S:=[g2373,g2383,g113,g2395,g2286,g2401,g2406,g2426,g2430,g2431]) (c:=[0,5,257,513,769,257,0,1025,0,0,1281,1537,0,1793,0,2049,2305]) (by decide +kernel) (push w2373 (push w2383 (push w113 (push w2395 (push w2286 (push w2401 (push w2406 (push w2426 (push w2430 (push w2431 emptyBook))))))))))
def g2433 : Family := [[4,7,10,13],[3,7,11],[13,14]]
theorem w2433 : Wins g2433 := branching (S:=[g14,g1063,g738,g2425]) (c:=[0,0,0,7,269,0,0,525,0,0,269,7,0,782,269,0,0]) (by decide +kernel) (push w14 (push w1063 (push w738 (push w2425 emptyBook))))
def g2434 : Family := [[1,2,3,4],[1,5],[4,7,10,13],[3,7,11],[13,14,16]]
theorem w2434 : Wins g2434 := branching (S:=[g2376,g2384,g2390,g2396,g2304,g2402,g2407,g2427,g2430,g2433]) (c:=[0,5,257,513,769,257,0,1025,0,0,1281,1537,0,1793,2049,0,2305]) (by decide +kernel) (push w2376 (push w2384 (push w2390 (push w2396 (push w2304 (push w2402 (push w2407 (push w2427 (push w2430 (push w2433 emptyBook))))))))))
def g2435 : Family := [[1,2,3,4],[1,5],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2435 : Wins g2435 := branching (S:=[g1074,g2385,g115,g1168,g2288,g2403,g2408,g2428,g2431,g2433]) (c:=[0,5,257,513,769,257,0,1025,0,0,1281,1537,0,1793,2049,2305,0]) (by decide +kernel) (push w1074 (push w2385 (push w115 (push w1168 (push w2288 (push w2403 (push w2408 (push w2428 (push w2431 (push w2433 emptyBook))))))))))
def g2436 : Family := [[1,2,3,4],[1,5],[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[4,12,16],[13,14,15,16]]
theorem w2436 : Wins g2436 := branching (S:=[g2377,g2386,g2391,g2397,g2398,g2306,g2404,g2409,g2423,g2429,g2432,g2434,g2435]) (c:=[0,5,268,524,780,1025,0,1292,0,0,1548,1804,2052,2316,2572,2828,3084]) (by decide +kernel) (push w2377 (push w2386 (push w2391 (push w2397 (push w2398 (push w2306 (push w2404 (push w2409 (push w2423 (push w2429 (push w2432 (push w2434 (push w2435 emptyBook)))))))))))))
def g2437 : Family := [[3,6],[4,16],[13,14,15,16]]
theorem w2437 : Wins g2437 := branching (S:=[g42,g1286,g1293]) (c:=[0,0,0,6,272,0,3,0,0,0,0,0,0,272,272,272,516]) (by decide +kernel) (push w42 (push w1286 (push w1293 emptyBook)))
def g2438 : Family := [[3,6],[11,12],[4,12,16],[13,14,15,16]]
theorem w2438 : Wins g2438 := branching (S:=[g1594,g1247,g2437,g1263,g1266,g1269,g1293]) (c:=[0,0,0,6,268,0,3,0,0,0,0,268,523,780,1036,1292,1548]) (by decide +kernel) (push w1594 (push w1247 (push w2437 (push w1263 (push w1266 (push w1269 (push w1293 emptyBook)))))))
def g2439 : Family := [[1,2,3,4],[1,6,11],[4,12],[13,14,15]]
theorem w2439 : Wins g2439 := branching (S:=[g456,g2201,g2229,g46,g2214,g2217,g2220]) (c:=[0,4,260,260,524,0,769,0,0,0,0,769,260,1028,1284,1540,0]) (by decide +kernel) (push w456 (push w2201 (push w2229 (push w46 (push w2214 (push w2217 (push w2220 emptyBook)))))))
def g2440 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,11,12],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2440 : Wins g2440 := branching (S:=[g768,g2202,g2207,g2230,g2242,g2241,g2438,g2243,g2244,g2245,g2246,g2247,g2439]) (c:=[0,9,265,521,777,1033,1289,0,0,1537,0,1801,2057,2313,2569,2825,3081]) (by decide +kernel) (push w768 (push w2202 (push w2207 (push w2230 (push w2242 (push w2241 (push w2438 (push w2243 (push w2244 (push w2245 (push w2246 (push w2247 (push w2439 emptyBook)))))))))))))
def g2441 : Family := [[3,6],[10,12],[4,12,16],[13,14,15,16]]
theorem w2441 : Wins g2441 := branching (S:=[g1596,g1247,g2437,g1263,g1266,g1269,g1293]) (c:=[0,0,0,6,268,0,3,0,0,0,268,0,522,780,1036,1292,1548]) (by decide +kernel) (push w1596 (push w1247 (push w2437 (push w1263 (push w1266 (push w1269 (push w1293 emptyBook)))))))
def g2442 : Family := [[1,6],[13,14,15]]
theorem w2442 : Wins g2442 := branching (S:=[g0,g10,g12,g14]) (c:=[0,6,0,0,0,0,1,0,0,0,0,0,0,257,513,769,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g2443 : Family := [[1,2,3,4],[1,6,16],[4,16],[13,14,15,16]]
theorem w2443 : Wins g2443 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2442]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,0,0,1040,1040,1040,1284]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2442 emptyBook))))))
def g2444 : Family := [[1,2,3,4],[1,6,16],[4,12,16],[14,15,16]]
theorem w2444 : Wins g2444 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1603]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,0,1040,0,1040,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1603 emptyBook))))))
def g2445 : Family := [[1,2,3,4],[1,6,16],[4,12,16],[13,15,16]]
theorem w2445 : Wins g2445 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1606]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,0,1040,1040,0,1040,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1606 emptyBook))))))
def g2446 : Family := [[1,2,3,4],[1,6,16],[4,12,16],[13,14,16]]
theorem w2446 : Wins g2446 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1608]) (c:=[0,16,272,528,784,0,1040,0,0,0,0,0,1040,1040,1040,0,1281]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1608 emptyBook))))))
def g2447 : Family := [[3,6,9],[9,10],[13,14,15]]
theorem w2447 : Wins g2447 := branching (S:=[g0,g1293,g10,g12,g14]) (c:=[0,0,0,9,0,0,9,0,0,266,9,0,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w1293 (push w10 (push w12 (push w14 emptyBook)))))
def g2448 : Family := [[3,6,9],[9,10,12],[4,12],[13,14,15]]
theorem w2448 : Wins g2448 := branching (S:=[g46,g1252,g1293,g2447,g1264,g1267,g1270]) (c:=[0,0,0,9,268,0,9,0,0,524,268,0,772,1036,1292,1548,0]) (by decide +kernel) (push w46 (push w1252 (push w1293 (push w2447 (push w1264 (push w1267 (push w1270 emptyBook)))))))
def g2449 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,12],[1,6,16],[4,12,16],[13,14,15,16]]
theorem w2449 : Wins g2449 := branching (S:=[g952,g1334,g2211,g2232,g2243,g2254,g2441,g2443,g2444,g2445,g2446,g2448]) (c:=[0,9,257,521,784,1033,1289,0,0,1537,1033,0,1801,2057,2313,2569,2817]) (by decide +kernel) (push w952 (push w1334 (push w2211 (push w2232 (push w2243 (push w2254 (push w2441 (push w2443 (push w2444 (push w2445 (push w2446 (push w2448 emptyBook))))))))))))
def g2450 : Family := [[3,6],[10,11],[13,14,15]]
theorem w2450 : Wins g2450 := branching (S:=[g419,g1293,g1081,g1082,g1083]) (c:=[0,0,0,6,0,0,3,0,0,0,267,266,0,515,771,1027,0]) (by decide +kernel) (push w419 (push w1293 (push w1081 (push w1082 (push w1083 emptyBook)))))
def g2451 : Family := [[3,6],[10,11],[4,16],[13,14,15,16]]
theorem w2451 : Wins g2451 := branching (S:=[g1590,g1335,g2437,g2450]) (c:=[0,0,0,6,272,0,3,0,0,0,523,522,0,272,272,272,772]) (by decide +kernel) (push w1590 (push w1335 (push w2437 (push w2450 emptyBook))))
def g2452 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11]]
theorem w2452 : Wins g2452 := branching (S:=[g730,g2196,g2206,g2225,g2240,g1335]) (c:=[0,9,265,521,777,1033,1033,0,0,1281,1033,1033,0,0,0,0,0]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w1335 emptyBook))))))
def g2453 : Family := [[1,5,9],[3,6,9],[9,10,11],[1,6,11],[13,14,15]]
theorem w2453 : Wins g2453 := branching (S:=[g456,g2201,g2255,g2450,g2442,g2214,g2217,g2220]) (c:=[0,9,0,265,0,265,521,0,0,769,265,1033,0,1289,1545,1801,0]) (by decide +kernel) (push w456 (push w2201 (push w2255 (push w2450 (push w2442 (push w2214 (push w2217 (push w2220 emptyBook))))))))
def g2454 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11],[1,6,11,16],[4,16],[13,14,15,16]]
theorem w2454 : Wins g2454 := branching (S:=[g953,g2203,g2212,g2233,g2244,g2256,g2451,g2443,g2452,g2453]) (c:=[0,9,265,521,784,1033,1289,0,0,1537,1033,1801,0,2064,2064,2064,2308]) (by decide +kernel) (push w953 (push w2203 (push w2212 (push w2233 (push w2244 (push w2256 (push w2451 (push w2443 (push w2452 (push w2453 emptyBook))))))))))
def g2455 : Family := [[3,6],[10,11,12],[4,12,16],[14,15,16]]
theorem w2455 : Wins g2455 := branching (S:=[g1591,g1263,g1335,g2234,g1404]) (c:=[0,0,0,6,268,0,3,0,0,0,268,268,528,0,784,784,1036]) (by decide +kernel) (push w1591 (push w1263 (push w1335 (push w2234 (push w1404 emptyBook)))))
def g2456 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11,12]]
theorem w2456 : Wins g2456 := branching (S:=[g730,g2196,g2206,g2225,g2240,g2234]) (c:=[0,9,265,521,777,1033,1033,0,0,1281,1033,1033,1033,0,0,0,0]) (by decide +kernel) (push w730 (push w2196 (push w2206 (push w2225 (push w2240 (push w2234 emptyBook))))))
def g2457 : Family := [[3,6,9],[9,10,11],[14,15]]
theorem w2457 : Wins g2457 := branching (S:=[g10,g1081,g1249]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,0,0,527,526,0]) (by decide +kernel) (push w10 (push w1081 (push w1249 emptyBook)))
def g2458 : Family := [[3,6,9],[9,10,11,12],[4,12]]
theorem w2458 : Wins g2458 := branching (S:=[g763,g1251,g1286,g1249]) (c:=[0,0,0,9,268,0,9,0,0,524,268,268,772,0,0,0,0]) (by decide +kernel) (push w763 (push w1251 (push w1286 (push w1249 emptyBook))))
def g2459 : Family := [[3,6,9],[9,10,11,12],[4,12],[14,15]]
theorem w2459 : Wins g2459 := branching (S:=[g1603,g1264,g1404,g2457,g2458]) (c:=[0,0,0,9,268,0,9,0,0,524,268,268,772,0,1039,1038,0]) (by decide +kernel) (push w1603 (push w1264 (push w1404 (push w2457 (push w2458 emptyBook)))))
def g2460 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[14,15,16]]
theorem w2460 : Wins g2460 := branching (S:=[g954,g1338,g2215,g2235,g2245,g2257,g2455,g2444,g2452,g2456,g2459]) (c:=[0,9,257,521,784,1033,1289,0,0,1537,1033,1801,2064,0,2320,2320,2561]) (by decide +kernel) (push w954 (push w1338 (push w2215 (push w2235 (push w2245 (push w2257 (push w2455 (push w2444 (push w2452 (push w2456 (push w2459 emptyBook)))))))))))
def g2461 : Family := [[3,6],[10,11,12],[4,12,16],[13,15,16]]
theorem w2461 : Wins g2461 := branching (S:=[g1605,g1266,g1335,g2234,g1409]) (c:=[0,0,0,6,268,0,3,0,0,0,268,268,528,784,0,784,1036]) (by decide +kernel) (push w1605 (push w1266 (push w1335 (push w2234 (push w1409 emptyBook)))))
def g2462 : Family := [[3,6,9],[9,10,11],[13,15]]
theorem w2462 : Wins g2462 := branching (S:=[g12,g1082,g1249]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,0,527,0,525,0]) (by decide +kernel) (push w12 (push w1082 (push w1249 emptyBook)))
def g2463 : Family := [[3,6,9],[9,10,11,12],[4,12],[13,15]]
theorem w2463 : Wins g2463 := branching (S:=[g1606,g1267,g1409,g2462,g2458]) (c:=[0,0,0,9,268,0,9,0,0,524,268,268,772,1039,0,1037,0]) (by decide +kernel) (push w1606 (push w1267 (push w1409 (push w2462 (push w2458 emptyBook)))))
def g2464 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[13,15,16]]
theorem w2464 : Wins g2464 := branching (S:=[g955,g1339,g2218,g2235,g2246,g2258,g2461,g2445,g2452,g2456,g2463]) (c:=[0,9,257,521,784,1033,1289,0,0,1537,1033,1801,2064,2320,0,2320,2561]) (by decide +kernel) (push w955 (push w1339 (push w2218 (push w2235 (push w2246 (push w2258 (push w2461 (push w2445 (push w2452 (push w2456 (push w2463 emptyBook)))))))))))
def g2465 : Family := [[3,6],[10,11,12],[4,12,16],[13,14,16]]
theorem w2465 : Wins g2465 := branching (S:=[g1592,g1269,g1335,g2234,g1414]) (c:=[0,0,0,6,268,0,3,0,0,0,268,268,528,784,784,0,1036]) (by decide +kernel) (push w1592 (push w1269 (push w1335 (push w2234 (push w1414 emptyBook)))))
def g2466 : Family := [[3,6,9],[9,10,11],[13,14]]
theorem w2466 : Wins g2466 := branching (S:=[g14,g1083,g1249]) (c:=[0,0,0,9,0,0,9,0,0,259,9,9,0,526,525,0,0]) (by decide +kernel) (push w14 (push w1083 (push w1249 emptyBook)))
def g2467 : Family := [[3,6,9],[9,10,11,12],[4,12],[13,14]]
theorem w2467 : Wins g2467 := branching (S:=[g1608,g1270,g1414,g2466,g2458]) (c:=[0,0,0,9,268,0,9,0,0,524,268,268,772,1038,1037,0,0]) (by decide +kernel) (push w1608 (push w1270 (push w1414 (push w2466 (push w2458 emptyBook)))))
def g2468 : Family := [[1,2,3,4],[1,5,9],[3,6,9],[9,10,11,12],[1,6,11,16],[4,12,16],[13,14,16]]
theorem w2468 : Wins g2468 := branching (S:=[g956,g1340,g2221,g2235,g2247,g2259,g2465,g2446,g2452,g2456,g2467]) (c:=[0,9,257,521,784,1033,1289,0,0,1537,1033,1801,2064,2320,2320,0,2561]) (by decide +kernel) (push w956 (push w1340 (push w2221 (push w2235 (push w2247 (push w2259 (push w2465 (push w2446 (push w2452 (push w2456 (push w2467 emptyBook)))))))))))
def g2469 : Family := [[5,9],[7,11,15],[13,14,15]]
theorem w2469 : Wins g2469 := branching (S:=[g972,g528,g1090]) (c:=[0,0,0,0,0,9,0,271,0,5,0,271,0,271,271,517,0]) (by decide +kernel) (push w972 (push w528 (push w1090 emptyBook)))
def g2470 : Family := [[3,7,11],[13,14]]
theorem w2470 : Wins g2470 := branching (S:=[g14,g1063]) (c:=[0,0,0,7,0,0,0,3,0,0,0,3,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1063 emptyBook))
def g2471 : Family := [[5,9],[3,7,11,15],[13,14,15]]
theorem w2471 : Wins g2471 := branching (S:=[g528,g1064,g2470]) (c:=[0,0,0,15,0,265,0,15,0,261,0,15,0,15,15,517,0]) (by decide +kernel) (push w528 (push w1064 (push w2470 emptyBook)))
def g2472 : Family := [[2,3,4],[5,9],[3,7,11,15]]
theorem w2472 : Wins g2472 := branching (S:=[g528,g1159,g1072]) (c:=[0,0,3,258,3,521,0,3,0,517,0,3,0,0,0,3,0]) (by decide +kernel) (push w528 (push w1159 (push w1072 emptyBook)))
def g2473 : Family := [[5,9],[7,11]]
theorem w2473 : Wins g2473 := branching (S:=[g971,g528]) (c:=[0,0,0,0,0,9,0,267,0,5,0,263,0,0,0,0,0]) (by decide +kernel) (push w971 (push w528 emptyBook))
def g2474 : Family := [[2,3,4],[5,9],[3,7,11]]
theorem w2474 : Wins g2474 := branching (S:=[g528,g2473,g1073]) (c:=[0,0,3,258,3,521,0,3,0,517,0,3,0,0,0,0,0]) (by decide +kernel) (push w528 (push w2473 (push w1073 emptyBook)))
def g2475 : Family := [[2,3,4],[5,9],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2475 : Wins g2475 := branching (S:=[g529,g2469,g721,g1074,g1176,g2471,g1192,g2472,g2474]) (c:=[0,0,3,260,515,777,0,1027,0,773,1284,3,0,1551,1805,2061,0]) (by decide +kernel) (push w529 (push w2469 (push w721 (push w1074 (push w1176 (push w2471 (push w1192 (push w2472 (push w2474 emptyBook)))))))))
def g2476 : Family := [[5,6,7],[3,6,9],[3,7,11,15]]
theorem w2476 : Wins g2476 := branching (S:=[g970,g1167,g276,g733,g83]) (c:=[0,0,0,6,0,262,515,774,0,262,0,1027,0,0,0,1027,0]) (by decide +kernel) (push w970 (push w1167 (push w276 (push w733 (push w83 emptyBook)))))
def g2477 : Family := [[5,6,7],[3,6,9],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2477 : Wins g2477 := branching (S:=[g115,g1252,g2237,g2288,g2385,g1264,g2476,g1270]) (c:=[0,0,0,6,263,263,519,774,0,1030,263,263,0,1287,1549,1799,0]) (by decide +kernel) (push w115 (push w1252 (push w2237 (push w2288 (push w2385 (push w1264 (push w2476 (push w1270 emptyBook))))))))
def g2478 : Family := [[1,2,4],[1,5,9],[4,7,10,13]]
theorem w2478 : Wins g2478 := branching (S:=[g528,g109,g500,g92,g503,g78]) (c:=[0,4,257,0,513,257,0,769,0,257,1025,0,0,1281,0,0,0]) (by decide +kernel) (push w528 (push w109 (push w500 (push w92 (push w503 (push w78 emptyBook))))))
def g2479 : Family := [[1,2,4],[1,5,9],[4,7,10]]
theorem w2479 : Wins g2479 := branching (S:=[g528,g78,g501,g2278]) (c:=[0,4,257,0,513,257,0,772,0,257,772,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w78 (push w501 (push w2278 emptyBook))))
def g2480 : Family := [[1,2,4],[1,5,9],[13,14]]
theorem w2480 : Wins g2480 := branching (S:=[g1138,g14,g2293]) (c:=[0,2,257,0,257,257,0,0,0,257,0,0,0,526,525,0,0]) (by decide +kernel) (push w1138 (push w14 (push w2293 emptyBook)))
def g2481 : Family := [[1,2,4],[1,5,9],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w2481 : Wins g2481 := branching (S:=[g2469,g115,g977,g2291,g1645,g2478,g2479,g2480]) (c:=[0,4,257,0,513,257,0,783,0,257,1025,1295,0,1551,1295,1799,0]) (by decide +kernel) (push w2469 (push w115 (push w977 (push w2291 (push w1645 (push w2478 (push w2479 (push w2480 emptyBook))))))))
def g2482 : Family := [[5,6,7],[3,6,9],[7,10,13],[3,7,11,15],[13,14,15]]
theorem w2482 : Wins g2482 := branching (S:=[g1429,g1252,g2237,g862,g1168,g1264,g2476,g1270]) (c:=[0,0,0,7,0,263,519,774,0,1030,263,263,0,1287,1549,1799,0]) (by decide +kernel) (push w1429 (push w1252 (push w2237 (push w862 (push w1168 (push w1264 (push w2476 (push w1270 emptyBook))))))))
def g2483 : Family := [[1,2,3,4],[1,9],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2483 : Wins g2483 := branching (S:=[g1074,g2385,g115,g1168,g2288,g2403,g2408,g2428,g2431,g2433]) (c:=[0,9,257,513,769,0,0,1025,0,257,1281,1537,0,1793,2049,2305,0]) (by decide +kernel) (push w1074 (push w2385 (push w115 (push w1168 (push w2288 (push w2403 (push w2408 (push w2428 (push w2431 (push w2433 emptyBook))))))))))
def g2484 : Family := [[5,7],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w2484 : Wins g2484 := branching (S:=[g0,g1466,g10,g12,g14]) (c:=[0,0,0,0,7,7,0,261,0,0,7,7,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w1466 (push w10 (push w12 (push w14 emptyBook)))))
def g2485 : Family := [[3,9],[4,10,13],[3,11,15],[13,14,15]]
theorem w2485 : Wins g2485 := branching (S:=[g1466,g568,g39,g328,g842,g838,g840]) (c:=[0,0,0,9,259,0,0,0,0,515,771,515,0,1027,1283,1539,0]) (by decide +kernel) (push w1466 (push w568 (push w39 (push w328 (push w842 (push w838 (push w840 emptyBook)))))))
def g2486 : Family := [[5,7],[4,7,10,13],[13,14,15]]
theorem w2486 : Wins g2486 := branching (S:=[g0,g39,g10,g12,g14]) (c:=[0,0,0,0,7,7,0,261,0,0,7,0,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w39 (push w10 (push w12 (push w14 emptyBook)))))
def g2487 : Family := [[3,9],[14,15]]
theorem w2487 : Wins g2487 := branching (S:=[g10,g1866]) (c:=[0,0,0,9,0,0,0,0,0,3,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1866 emptyBook))
def g2488 : Family := [[3,9],[13,15]]
theorem w2488 : Wins g2488 := branching (S:=[g12,g1866]) (c:=[0,0,0,9,0,0,0,0,0,3,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1866 emptyBook))
def g2489 : Family := [[3,9],[13,14]]
theorem w2489 : Wins g2489 := branching (S:=[g14,g1866]) (c:=[0,0,0,9,0,0,0,0,0,3,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1866 emptyBook))
def g2490 : Family := [[5,7],[3,9],[4,7,10,13],[3,7,11,15],[13,14,15]]
theorem w2490 : Wins g2490 := branching (S:=[g2484,g2237,g2485,g2486,g2487,g2488,g2489]) (c:=[0,0,0,9,263,263,0,517,0,771,263,263,0,1031,1287,1543,0]) (by decide +kernel) (push w2484 (push w2237 (push w2485 (push w2486 (push w2487 (push w2488 (push w2489 emptyBook)))))))
def g2491 : Family := [[1,2,3],[1,5,9],[3,7,11,15]]
theorem w2491 : Wins g2491 := branching (S:=[g528,g1167,g970,g733,g1169,g1063]) (c:=[0,3,257,513,0,257,0,769,0,257,0,1025,0,0,0,1281,0]) (by decide +kernel) (push w528 (push w1167 (push w970 (push w733 (push w1169 (push w1063 emptyBook))))))
def g2492 : Family := [[2,3,4],[13,14,15]]
theorem w2492 : Wins g2492 := branching (S:=[g0,g730]) (c:=[0,0,3,2,2,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w730 emptyBook))
def g2493 : Family := [[1,2,3,4],[1,5,9]]
theorem w2493 : Wins g2493 := branching (S:=[g730,[]]) (c:=[0,5,257,257,257,257,0,0,0,257,0,0,0,0,0,0,0]) (by decide +kernel) (push w730 (push noGoals emptyBook))
def g2494 : Family := [[1,2,3,4],[1,5,9],[13,14,15]]
theorem w2494 : Wins g2494 := branching (S:=[g2492,g0,g2493]) (c:=[0,5,257,257,257,257,0,0,0,257,0,0,0,526,525,525,0]) (by decide +kernel) (push w2492 (push w0 (push w2493 emptyBook)))
def g2495 : Family := [[1,5,9],[3,7,11]]
theorem w2495 : Wins g2495 := branching (S:=[g1063,g2278]) (c:=[0,5,0,263,0,1,0,259,0,1,0,259,0,0,0,0,0]) (by decide +kernel) (push w1063 (push w2278 emptyBook))
def g2496 : Family := [[1,5,9],[3,7,11,15],[14,15]]
theorem w2496 : Wins g2496 := branching (S:=[g528,g2278,g2283,g2251,g2495]) (c:=[0,15,0,271,0,527,0,271,0,783,0,271,0,0,271,1038,0]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2495 emptyBook)))))
def g2497 : Family := [[1,2,3,4],[1,5,9],[3,7,11,15]]
theorem w2497 : Wins g2497 := branching (S:=[g1072,g1167,g970,g733,g1169,g1063]) (c:=[0,5,257,513,257,257,0,769,0,257,0,1025,0,0,0,1281,0]) (by decide +kernel) (push w1072 (push w1167 (push w970 (push w733 (push w1169 (push w1063 emptyBook))))))
def g2498 : Family := [[1,2,3,4],[1,5,9],[3,7,11]]
theorem w2498 : Wins g2498 := branching (S:=[g528,g1063,g971,g2278]) (c:=[0,3,257,513,257,257,0,771,0,257,0,771,0,0,0,0,0]) (by decide +kernel) (push w528 (push w1063 (push w971 (push w2278 emptyBook))))
def g2499 : Family := [[1,2,3,4],[1,5,9],[4,7,13],[3,7,11,15],[13,14,15]]
theorem w2499 : Wins g2499 := branching (S:=[g2471,g2403,g1645,g2491,g2308,g2494,g2496,g2497,g2498]) (c:=[0,4,257,513,781,257,0,1037,0,257,0,1287,0,1540,1805,2061,0]) (by decide +kernel) (push w2471 (push w2403 (push w1645 (push w2491 (push w2308 (push w2494 (push w2496 (push w2497 (push w2498 emptyBook)))))))))
def g2500 : Family := [[7,10,13],[3,7,15],[13,14,15]]
theorem w2500 : Wins g2500 := branching (S:=[g0,g847,g10,g1169,g14]) (c:=[0,0,0,7,0,0,0,269,0,0,7,0,0,519,781,1031,0]) (by decide +kernel) (push w0 (push w847 (push w10 (push w1169 (push w14 emptyBook)))))
def g2501 : Family := [[1,2,3,4],[1,5,9],[4,7,10]]
theorem w2501 : Wins g2501 := branching (S:=[g528,g78,g501,g2278]) (c:=[0,4,257,257,513,257,0,772,0,257,772,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w78 (push w501 (push w2278 emptyBook))))
def g2502 : Family := [[1,2,3,4],[1,5,9],[4,7,10,13]]
theorem w2502 : Wins g2502 := branching (S:=[g1077,g109,g500,g92,g503,g78]) (c:=[0,5,257,257,513,257,0,769,0,257,1025,0,0,1281,0,0,0]) (by decide +kernel) (push w1077 (push w109 (push w500 (push w92 (push w503 (push w78 emptyBook))))))
def g2503 : Family := [[1,5,9],[4,7,10]]
theorem w2503 : Wins g2503 := branching (S:=[g78,g2278]) (c:=[0,5,0,0,263,1,0,260,0,1,260,0,0,0,0,0,0]) (by decide +kernel) (push w78 (push w2278 emptyBook))
def g2504 : Family := [[1,5,9],[4,7,10,13],[13,14]]
theorem w2504 : Wins g2504 := branching (S:=[g528,g2278,g2283,g2251,g2503]) (c:=[0,13,0,0,269,525,0,269,0,781,269,0,0,1038,269,0,0]) (by decide +kernel) (push w528 (push w2278 (push w2283 (push w2251 (push w2503 emptyBook)))))
def g2505 : Family := [[1,2,3,4],[1,5,9],[4,7,10,13],[3,7,15],[13,14,15]]
theorem w2505 : Wins g2505 := branching (S:=[g529,g2408,g2478,g2500,g2312,g2494,g2501,g2502,g2504]) (c:=[0,3,257,527,769,257,0,1039,0,257,1287,0,0,1551,1807,2051,0]) (by decide +kernel) (push w529 (push w2408 (push w2478 (push w2500 (push w2312 (push w2494 (push w2501 (push w2502 (push w2504 emptyBook)))))))))
def g2506 : Family := [[1,3,4],[1,5,9],[4,7,10]]
theorem w2506 : Wins g2506 := branching (S:=[g528,g78,g501,g2278]) (c:=[0,4,0,257,513,257,0,772,0,257,772,0,0,0,0,0,0]) (by decide +kernel) (push w528 (push w78 (push w501 (push w2278 emptyBook))))
def g2507 : Family := [[1,2,3],[1,5,9],[14,15]]
theorem w2507 : Wins g2507 := branching (S:=[g1157,g10,g2298]) (c:=[0,2,257,257,0,257,0,0,0,257,0,0,0,0,527,526,0]) (by decide +kernel) (push w1157 (push w10 (push w2298 emptyBook)))
def g2508 : Family := [[1,2,3,4],[1,5,9],[4,7,10],[3,7,11]]
theorem w2508 : Wins g2508 := branching (S:=[g1194,g2425,g2293,g2298,g2355,g2493]) (c:=[0,3,257,519,775,257,0,1027,0,257,1287,1287,0,0,0,0,0]) (by decide +kernel) (push w1194 (push w2425 (push w2293 (push w2298 (push w2355 (push w2493 emptyBook))))))
def g2509 : Family := [[1,2,3,4],[1,5,9],[4,7,10],[3,7,11,15],[14,15]]
theorem w2509 : Wins g2509 := branching (S:=[g1192,g2506,g2479,g2507,g2428,g2311,g2496,g2501,g2508]) (c:=[0,15,271,527,775,1025,0,1295,0,1025,1540,1807,0,0,1807,2062,0]) (by decide +kernel) (push w1192 (push w2506 (push w2479 (push w2507 (push w2428 (push w2311 (push w2496 (push w2501 (push w2508 emptyBook)))))))))
def g2510 : Family := [[1,3,4],[1,5,9],[3,7,11,15]]
theorem w2510 : Wins g2510 := branching (S:=[g528,g970,g1167,g733,g1169,g1063]) (c:=[0,3,0,257,513,513,0,769,0,513,0,1025,0,0,0,1281,0]) (by decide +kernel) (push w528 (push w970 (push w1167 (push w733 (push w1169 (push w1063 emptyBook))))))
def g2511 : Family := [[1,2,3,4],[1,5,9],[4,7,10,13],[3,7,11,15],[13,15]]
theorem w2511 : Wins g2511 := branching (S:=[g2472,g2510,g2478,g2491,g2431,g2308,g2497,g2502,g2501,g2498]) (c:=[0,13,269,527,781,1025,0,1293,0,1025,1549,1807,0,2063,0,2317,0]) (by decide +kernel) (push w2472 (push w2510 (push w2478 (push w2491 (push w2431 (push w2308 (push w2497 (push w2502 (push w2501 (push w2498 emptyBook))))))))))
def g2512 : Family := [[1,3,4],[1,5,9],[3,7,11]]
theorem w2512 : Wins g2512 := branching (S:=[g528,g971,g1063,g2278]) (c:=[0,3,0,257,513,513,0,771,0,513,0,771,0,0,0,0,0]) (by decide +kernel) (push w528 (push w971 (push w1063 (push w2278 emptyBook))))
def g2513 : Family := [[1,2,3],[1,5,9],[3,7,11]]
theorem w2513 : Wins g2513 := branching (S:=[g528,g1063,g971,g2278]) (c:=[0,3,257,513,0,257,0,771,0,257,0,771,0,0,0,0,0]) (by decide +kernel) (push w528 (push w1063 (push w971 (push w2278 emptyBook))))
def g2514 : Family := [[1,2,3,4],[1,5,9],[4,7,10,13],[3,7,11],[13,14]]
theorem w2514 : Wins g2514 := branching (S:=[g2474,g2512,g2480,g2513,g2433,g2309,g2498,g2504,g2508]) (c:=[0,13,269,519,781,1025,0,1293,0,1025,1549,1795,0,2062,1549,0,0]) (by decide +kernel) (push w2474 (push w2512 (push w2480 (push w2513 (push w2433 (push w2309 (push w2498 (push w2504 (push w2508 emptyBook)))))))))
def g2515 : Family := [[1,2,3,4],[5,6,7],[1,5,9],[3,6,9],[4,7,10,13],[3,7,11,15],[1,6,11],[13,14,15]]
theorem w2515 : Wins g2515 := branching (S:=[g2475,g2477,g2481,g2482,g2483,g2490,g2358,g2435,g2499,g2505,g2509,g2511,g2514]) (c:=[0,6,257,518,769,1030,1281,1542,0,1798,2054,2310,0,2566,2822,3078,0]) (by decide +kernel) (push w2475 (push w2477 (push w2481 (push w2482 (push w2483 (push w2490 (push w2358 (push w2435 (push w2499 (push w2505 (push w2509 (push w2511 (push w2514 emptyBook)))))))))))))
def g2516 : Family := [[1,2,3,4],[5,6,7],[1,5,9],[3,6,9],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[1,6,11,16],[4,12,16],[13,14,15,16]]
theorem w2516 : Wins g2516 := branching (S:=[g963,g2204,g2224,g2239,g2248,g2262,g2359,g2436,g2440,g2449,g2454,g2460,g2464,g2468,g2515]) (c:=[0,9,263,519,775,1031,1287,1542,0,1798,2055,2311,2567,2823,3079,3335,3596]) (by decide +kernel) (push w963 (push w2204 (push w2224 (push w2239 (push w2248 (push w2262 (push w2359 (push w2436 (push w2440 (push w2449 (push w2454 (push w2460 (push w2464 (push w2468 (push w2515 emptyBook)))))))))))))))
def g2517 : Family := [[5,6,7],[0,6,10],[4,7,10,13],[13,14,15,16]]
theorem w2517 : Wins g2517 := branching (S:=[g331,g201,g1261,g31,g53,g332,g333,g334,g79]) (c:=[6,0,0,0,262,6,519,774,0,0,1030,0,0,1286,1542,1798,2054]) (by decide +kernel) (push w331 (push w201 (push w1261 (push w31 (push w53 (push w332 (push w333 (push w334 (push w79 emptyBook)))))))))
def g2518 : Family := [[5,6,7],[0,2,6],[4,7,13],[13,14,15,16]]
theorem w2518 : Wins g2518 := branching (S:=[g53,g1433,g1741,g32,g1684,g58,g59,g60]) (c:=[6,0,6,0,263,6,519,774,0,0,0,0,0,1031,1286,1542,1798]) (by decide +kernel) (push w53 (push w1433 (push w1741 (push w32 (push w1684 (push w58 (push w59 (push w60 emptyBook))))))))
def g2519 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,14,15,16]]
theorem w2519 : Wins g2519 := branching (S:=[g331,g1435,g1423,g31,g53,g1436,g333,g334,g79]) (c:=[6,0,6,0,263,6,519,774,0,0,1030,0,0,1287,1542,1798,2054]) (by decide +kernel) (push w331 (push w1435 (push w1423 (push w31 (push w53 (push w1436 (push w333 (push w334 (push w79 emptyBook)))))))))
def g2520 : Family := [[0,2,6],[4,16],[13,14,15,16]]
theorem w2520 : Wins g2520 := branching (S:=[g213,g1354,g1671,g1763,g1680]) (c:=[16,0,272,0,528,0,784,0,0,0,0,0,0,528,528,528,1028]) (by decide +kernel) (push w213 (push w1354 (push w1671 (push w1763 (push w1680 emptyBook)))))
def g2521 : Family := [[0,2,6,10],[10,11],[4,16],[13,14,15,16]]
theorem w2521 : Wins g2521 := branching (S:=[g42,g1798,g2520,g1820]) (c:=[10,0,10,0,272,0,10,0,0,0,523,10,0,272,272,272,772]) (by decide +kernel) (push w42 (push w1798 (push w2520 (push w1820 emptyBook))))
def g2522 : Family := [[0,2,6,10],[10,11,12],[4,12,16],[14,15,16]]
theorem w2522 : Wins g2522 := branching (S:=[g43,g1436,g1684,g1798,g1822,g1672]) (c:=[10,0,10,0,268,0,10,0,0,0,524,268,784,0,1040,1040,1292]) (by decide +kernel) (push w43 (push w1436 (push w1684 (push w1798 (push w1822 (push w1672 emptyBook))))))
def g2523 : Family := [[5,6,7],[0,2,6,10]]
theorem w2523 : Wins g2523 := branching (S:=[[],g1424]) (c:=[6,0,6,0,0,6,261,6,0,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1424 emptyBook))
def g2524 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,15,16]]
theorem w2524 : Wins g2524 := branching (S:=[g333,g1437,g1444,g36,g58,g1685,g2523]) (c:=[6,0,6,0,263,6,519,774,0,0,1030,0,0,1287,0,1549,1549]) (by decide +kernel) (push w333 (push w1437 (push w1444 (push w36 (push w58 (push w1685 (push w2523 emptyBook)))))))
def g2525 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,14,16]]
theorem w2525 : Wins g2525 := branching (S:=[g334,g1438,g1446,g38,g59,g1686,g2523]) (c:=[6,0,6,0,263,6,519,774,0,0,1030,0,0,1287,1549,0,1549]) (by decide +kernel) (push w334 (push w1438 (push w1446 (push w38 (push w59 (push w1686 (push w2523 emptyBook)))))))
def g2526 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,14,15]]
theorem w2526 : Wins g2526 := branching (S:=[g79,g1439,g1425,g39,g60,g1672,g2523]) (c:=[6,0,6,0,263,6,519,774,0,0,1030,0,0,1287,1549,1549,0]) (by decide +kernel) (push w79 (push w1439 (push w1425 (push w39 (push w60 (push w1672 (push w2523 emptyBook)))))))
def g2527 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,12,16],[13,14,15,16]]
theorem w2527 : Wins g2527 := branching (S:=[g335,g2517,g1814,g1923,g2014,g2074,g2518,g2519,g2521,g2522,g2524,g2525,g2526]) (c:=[12,0,268,0,524,775,1031,1292,0,0,1548,1804,2055,2311,2572,2828,3084]) (by decide +kernel) (push w335 (push w2517 (push w1814 (push w1923 (push w2014 (push w2074 (push w2518 (push w2519 (push w2521 (push w2522 (push w2524 (push w2525 (push w2526 emptyBook)))))))))))))
def g2528 : Family := [[5,6,7,8],[0,6],[4,7,13],[13,14,15,16]]
theorem w2528 : Wins g2528 := branching (S:=[g53,g52,g263,g32,g346,g58,g59,g60]) (c:=[6,0,0,0,262,6,512,774,6,0,0,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w53 (push w52 (push w263 (push w32 (push w346 (push w58 (push w59 (push w60 emptyBook))))))))
def g2529 : Family := [[5,6,7,8],[0,2,6],[4,7,13],[13,14,15,16]]
theorem w2529 : Wins g2529 := branching (S:=[g53,g1433,g1741,g1787,g1684,g1815]) (c:=[6,0,6,0,263,6,519,781,6,0,0,0,0,1031,1293,1293,1293]) (by decide +kernel) (push w53 (push w1433 (push w1741 (push w1787 (push w1684 (push w1815 emptyBook))))))
def g2530 : Family := [[0,2,6],[4,8,16],[14,15,16]]
theorem w2530 : Wins g2530 := branching (S:=[g213,g1354,g1671,g1763,g1957]) (c:=[16,0,272,0,528,0,784,0,528,0,0,0,0,0,528,528,1028]) (by decide +kernel) (push w213 (push w1354 (push w1671 (push w1763 (push w1957 emptyBook)))))
def g2531 : Family := [[0,2,6],[4,8,16],[13,15,16]]
theorem w2531 : Wins g2531 := branching (S:=[g213,g1354,g1671,g1763,g1960]) (c:=[16,0,272,0,528,0,784,0,528,0,0,0,0,528,0,528,1028]) (by decide +kernel) (push w213 (push w1354 (push w1671 (push w1763 (push w1960 emptyBook)))))
def g2532 : Family := [[0,2,6],[4,8,16],[13,14,16]]
theorem w2532 : Wins g2532 := branching (S:=[g213,g1354,g1671,g1763,g1963]) (c:=[16,0,272,0,528,0,784,0,528,0,0,0,0,528,528,0,1028]) (by decide +kernel) (push w213 (push w1354 (push w1671 (push w1763 (push w1963 emptyBook)))))
def g2533 : Family := [[0,2,6],[4,8],[13,14,15]]
theorem w2533 : Wins g2533 := branching (S:=[g65,g1680,g1957,g1960,g1963]) (c:=[2,0,0,0,264,0,0,0,260,0,0,0,0,516,772,1028,0]) (by decide +kernel) (push w65 (push w1680 (push w1957 (push w1960 (push w1963 emptyBook)))))
def g2534 : Family := [[5,6,7,8],[0,2,6],[2,7],[4,7,13],[4,8,16],[13,14,15,16]]
theorem w2534 : Wins g2534 := branching (S:=[g370,g1355,g1819,g1938,g2024,g2101,g2520,g2530,g2531,g2532,g2533]) (c:=[2,0,263,0,519,775,1031,1282,1543,0,0,0,0,1799,2055,2311,2567]) (by decide +kernel) (push w370 (push w1355 (push w1819 (push w1938 (push w2024 (push w2101 (push w2520 (push w2530 (push w2531 (push w2532 (push w2533 emptyBook)))))))))))
def g2535 : Family := [[0,2,6],[15,16]]
theorem w2535 : Wins g2535 := branching (S:=[g35,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w1671 emptyBook))
def g2536 : Family := [[0,2,6],[14,16]]
theorem w2536 : Wins g2536 := branching (S:=[g37,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w1671 emptyBook))
def g2537 : Family := [[0,2,6],[11,12],[4,8,12,16],[14,15,16]]
theorem w2537 : Wins g2537 := branching (S:=[g215,g1357,g1684,g1767,g2530,g2535,g2536,g1957]) (c:=[12,0,268,0,524,0,780,0,524,0,0,524,1035,0,1292,1548,1804]) (by decide +kernel) (push w215 (push w1357 (push w1684 (push w1767 (push w2530 (push w2535 (push w2536 (push w1957 emptyBook))))))))
def g2538 : Family := [[5,6,7,8],[0,2,6],[4,7,13],[13,15,16]]
theorem w2538 : Wins g2538 := branching (S:=[g58,g1815,g1769,g1787,g2535]) (c:=[6,0,6,0,269,6,519,781,6,0,0,0,0,1031,0,269,269]) (by decide +kernel) (push w58 (push w1815 (push w1769 (push w1787 (push w2535 emptyBook)))))
def g2539 : Family := [[5,6,7,8],[0,2,6],[4,7,13],[13,14,16]]
theorem w2539 : Wins g2539 := branching (S:=[g59,g1815,g1771,g1787,g2536]) (c:=[6,0,6,0,269,6,519,781,6,0,0,0,0,1031,269,0,269]) (by decide +kernel) (push w59 (push w1815 (push w1771 (push w1787 (push w2536 emptyBook)))))
def g2540 : Family := [[5,6,7,8],[0,2,6],[4,7,13],[13,14,15]]
theorem w2540 : Wins g2540 := branching (S:=[g60,g1815,g1487,g1787,g1957]) (c:=[6,0,6,0,269,6,519,781,6,0,0,0,0,1031,269,269,0]) (by decide +kernel) (push w60 (push w1815 (push w1487 (push w1787 (push w1957 emptyBook)))))
def g2541 : Family := [[5,6,7,8],[0,2,6],[2,7,12],[11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w2541 : Wins g2541 := branching (S:=[g347,g2528,g1816,g1936,g2023,g2098,g2518,g2529,g2534,g2537,g2538,g2539,g2540]) (c:=[12,0,268,0,524,780,1036,1292,1548,0,0,1804,2059,2311,2572,2828,3084]) (by decide +kernel) (push w347 (push w2528 (push w1816 (push w1936 (push w2023 (push w2098 (push w2518 (push w2529 (push w2534 (push w2537 (push w2538 (push w2539 (push w2540 emptyBook)))))))))))))
def g2542 : Family := [[5,6,7,8],[0,6,10],[4,7,10,13],[13,14,15,16]]
theorem w2542 : Wins g2542 := branching (S:=[g331,g49,g264,g31,g53,g209,g333,g334,g79]) (c:=[6,0,0,0,266,6,522,774,6,0,1030,0,0,1290,1542,1798,2054]) (by decide +kernel) (push w331 (push w49 (push w264 (push w31 (push w53 (push w209 (push w333 (push w334 (push w79 emptyBook)))))))))
def g2543 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10]]
theorem w2543 : Wins g2543 := branching (S:=[g48,g1434,g1424,g33,g1671]) (c:=[10,0,10,0,263,263,519,778,263,0,1031,0,0,0,0,0,0]) (by decide +kernel) (push w48 (push w1434 (push w1424 (push w33 (push w1671 emptyBook)))))
def g2544 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,15,16]]
theorem w2544 : Wins g2544 := branching (S:=[g333,g1817,g1444,g1788,g1815,g2543]) (c:=[6,0,6,0,269,6,519,781,6,0,1037,0,0,1295,0,269,269]) (by decide +kernel) (push w333 (push w1817 (push w1444 (push w1788 (push w1815 (push w2543 emptyBook))))))
def g2545 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,14,16]]
theorem w2545 : Wins g2545 := branching (S:=[g334,g1817,g1446,g1788,g1815,g2543]) (c:=[6,0,6,0,269,6,519,781,6,0,1037,0,0,1294,269,0,269]) (by decide +kernel) (push w334 (push w1817 (push w1446 (push w1788 (push w1815 (push w2543 emptyBook))))))
def g2546 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,14,15]]
theorem w2546 : Wins g2546 := branching (S:=[g79,g1817,g1425,g1788,g1815,g2543]) (c:=[6,0,6,0,269,6,519,781,6,0,1037,0,0,1294,269,269,0]) (by decide +kernel) (push w79 (push w1817 (push w1425 (push w1788 (push w1815 (push w2543 emptyBook))))))
def g2547 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w2547 : Wins g2547 := branching (S:=[g348,g2542,g1818,g1937,g261,g2099,g2519,g2529,g349,g351,g2544,g2545,g2546]) (c:=[10,0,268,0,524,780,1034,1292,1548,0,1804,0,2058,2314,2572,2828,3084]) (by decide +kernel) (push w348 (push w2542 (push w1818 (push w1937 (push w261 (push w2099 (push w2519 (push w2529 (push w349 (push w351 (push w2544 (push w2545 (push w2546 emptyBook)))))))))))))
def g2548 : Family := [[0,3,8],[3,6],[0,2,6],[4,8,16],[13,14,15,16]]
theorem w2548 : Wins g2548 := branching (S:=[g405,g1347,g1619,g1819,g2024,g2520,g2530,g2531,g2532,g2533]) (c:=[3,0,262,518,771,0,1027,0,1283,0,0,0,0,1539,1795,2051,2307]) (by decide +kernel) (push w405 (push w1347 (push w1619 (push w1819 (push w2024 (push w2520 (push w2530 (push w2531 (push w2532 (push w2533 emptyBook))))))))))
def g2549 : Family := [[0,3,8],[3,6],[4,8,16],[13,14,15,16]]
theorem w2549 : Wins g2549 := branching (S:=[g20,g1619,g9,g42,g62,g63,g64,g65]) (c:=[3,0,0,262,515,0,3,0,771,0,0,0,0,1027,1283,1539,1795]) (by decide +kernel) (push w20 (push w1619 (push w9 (push w42 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g2550 : Family := [[0,2,6,10],[10,11],[4,8,16],[14,15,16]]
theorem w2550 : Wins g2550 := branching (S:=[g62,g1798,g2530,g413]) (c:=[10,0,10,0,272,0,10,0,272,0,523,10,0,0,272,272,778]) (by decide +kernel) (push w62 (push w1798 (push w2530 (push w413 emptyBook))))
def g2551 : Family := [[0,2,6,10],[10,11],[4,8,16],[13,15,16]]
theorem w2551 : Wins g2551 := branching (S:=[g63,g1798,g2531,g415]) (c:=[10,0,10,0,272,0,10,0,272,0,523,10,0,272,0,272,778]) (by decide +kernel) (push w63 (push w1798 (push w2531 (push w415 emptyBook))))
def g2552 : Family := [[0,2,6,10],[10,11],[4,8,16],[13,14,16]]
theorem w2552 : Wins g2552 := branching (S:=[g64,g1798,g2532,g417]) (c:=[10,0,10,0,272,0,10,0,272,0,523,10,0,272,272,0,778]) (by decide +kernel) (push w64 (push w1798 (push w2532 (push w417 emptyBook))))
def g2553 : Family := [[0,2,6,10],[10,11],[4,8],[13,14,15]]
theorem w2553 : Wins g2553 := branching (S:=[g65,g1820,g2533,g413,g415,g417]) (c:=[10,0,10,0,264,0,10,0,260,0,523,10,0,778,1034,1290,0]) (by decide +kernel) (push w65 (push w1820 (push w2533 (push w413 (push w415 (push w417 emptyBook))))))
def g2554 : Family := [[0,3,8],[3,6],[0,2,6,10],[10,11],[4,8,16],[13,14,15,16]]
theorem w2554 : Wins g2554 := branching (S:=[g406,g1356,g1621,g1821,g2025,g2521,g2548,g2549,g2550,g2551,g2552,g2553]) (c:=[3,0,259,518,771,0,1027,0,1283,0,1547,1802,0,2051,2307,2563,2819]) (by decide +kernel) (push w406 (push w1356 (push w1621 (push w1821 (push w2025 (push w2521 (push w2548 (push w2549 (push w2550 (push w2551 (push w2552 (push w2553 emptyBook))))))))))))
def g2555 : Family := [[0,2,6,10],[10,11,12],[4,8,12]]
theorem w2555 : Wins g2555 := branching (S:=[g22,g1434,g1671,g240]) (c:=[10,0,10,0,268,0,10,0,268,0,524,268,778,0,0,0,0]) (by decide +kernel) (push w22 (push w1434 (push w1671 (push w240 emptyBook))))
def g2556 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[15,16]]
theorem w2556 : Wins g2556 := branching (S:=[g425,g1358,g1822,g2026,g2535,g67,g1798,g2555]) (c:=[16,0,272,0,528,0,784,0,528,0,1036,1290,1552,0,0,528,1807]) (by decide +kernel) (push w425 (push w1358 (push w1822 (push w2026 (push w2535 (push w67 (push w1798 (push w2555 emptyBook))))))))
def g2557 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[14,16]]
theorem w2557 : Wins g2557 := branching (S:=[g425,g1358,g1822,g2026,g2536,g68,g1798,g2555]) (c:=[16,0,272,0,528,0,784,0,528,0,1036,1290,1552,0,528,0,1806]) (by decide +kernel) (push w425 (push w1358 (push w1822 (push w2026 (push w2536 (push w68 (push w1798 (push w2555 emptyBook))))))))
def g2558 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10],[14,15]]
theorem w2558 : Wins g2558 := branching (S:=[g84,g1672,g1488,g319,g1957,g2543]) (c:=[10,0,10,0,263,263,519,778,263,0,1031,0,0,0,1295,1294,0]) (by decide +kernel) (push w84 (push w1672 (push w1488 (push w319 (push w1957 (push w2543 emptyBook))))))
def g2559 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10],[4,8,12,16],[14,15,16]]
theorem w2559 : Wins g2559 := branching (S:=[g351,g1359,g1823,g1940,g2027,g320,g2522,g2537,g2550,g2556,g2557,g2558]) (c:=[10,0,263,0,519,775,1031,1290,1543,0,1799,10,2055,0,2311,2567,2828]) (by decide +kernel) (push w351 (push w1359 (push w1823 (push w1940 (push w2027 (push w320 (push w2522 (push w2537 (push w2550 (push w2556 (push w2557 (push w2558 emptyBook))))))))))))
def g2560 : Family := [[5,6,7,8],[0,6,10]]
theorem w2560 : Wins g2560 := branching (S:=[[],g80]) (c:=[6,0,0,0,0,6,256,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g2561 : Family := [[5,6,7,8],[0,6,10],[4,7,10,13],[13,15,16]]
theorem w2561 : Wins g2561 := branching (S:=[g333,g210,g266,g36,g58,g371,g2560]) (c:=[6,0,0,0,266,6,522,774,6,0,1030,0,0,1290,0,1549,1549]) (by decide +kernel) (push w333 (push w210 (push w266 (push w36 (push w58 (push w371 (push w2560 emptyBook)))))))
def g2562 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,16]]
theorem w2562 : Wins g2562 := branching (S:=[g229,g2560,g1817,g1943,g2030,g1788,g2523,g1815,g2543]) (c:=[13,0,269,0,525,781,1037,1293,1549,0,1805,0,0,2064,0,0,525]) (by decide +kernel) (push w229 (push w2560 (push w1817 (push w1943 (push w2030 (push w1788 (push w2523 (push w1815 (push w2543 emptyBook)))))))))
def g2563 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,15]]
theorem w2563 : Wins g2563 := branching (S:=[g229,g2560,g1817,g1943,g2030,g1788,g2523,g1815,g2543]) (c:=[13,0,269,0,525,781,1037,1293,1549,0,1805,0,0,2063,0,525,0]) (by decide +kernel) (push w229 (push w2560 (push w1817 (push w1943 (push w2030 (push w1788 (push w2523 (push w1815 (push w2543 emptyBook)))))))))
def g2564 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12,16],[13,15,16]]
theorem w2564 : Wins g2564 := branching (S:=[g353,g2561,g1824,g1941,g2028,g2106,g2524,g2538,g2544,g2551,g2556,g2562,g2563]) (c:=[10,0,268,0,524,775,1031,1292,1548,0,1804,2060,2311,2567,0,2828,3084]) (by decide +kernel) (push w353 (push w2561 (push w1824 (push w1941 (push w2028 (push w2106 (push w2524 (push w2538 (push w2544 (push w2551 (push w2556 (push w2562 (push w2563 emptyBook)))))))))))))
def g2565 : Family := [[5,6,7,8],[0,6,10],[4,7,10,13],[13,14,16]]
theorem w2565 : Wins g2565 := branching (S:=[g334,g211,g267,g38,g59,g372,g2560]) (c:=[6,0,0,0,266,6,522,774,6,0,1030,0,0,1290,1549,0,1549]) (by decide +kernel) (push w334 (push w211 (push w267 (push w38 (push w59 (push w372 (push w2560 emptyBook)))))))
def g2566 : Family := [[5,6,7,8],[0,2,6,10],[4,7,10,13],[13,14]]
theorem w2566 : Wins g2566 := branching (S:=[g229,g2560,g1817,g1943,g2030,g1788,g2523,g1815,g2543]) (c:=[13,0,269,0,525,781,1037,1293,1549,0,1805,0,0,2062,525,0,0]) (by decide +kernel) (push w229 (push w2560 (push w1817 (push w1943 (push w2030 (push w1788 (push w2523 (push w1815 (push w2543 emptyBook)))))))))
def g2567 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12,16],[13,14,16]]
theorem w2567 : Wins g2567 := branching (S:=[g355,g2565,g1825,g1942,g2029,g2107,g2525,g2539,g2545,g2552,g2557,g2562,g2566]) (c:=[10,0,268,0,524,775,1031,1292,1548,0,1804,2060,2311,2567,2828,0,3084]) (by decide +kernel) (push w355 (push w2565 (push w1825 (push w1942 (push w2029 (push w2107 (push w2525 (push w2539 (push w2545 (push w2552 (push w2557 (push w2562 (push w2566 emptyBook)))))))))))))
def g2568 : Family := [[5,6,7,8],[0,6,10],[4,7,10,13],[13,14,15]]
theorem w2568 : Wins g2568 := branching (S:=[g79,g50,g81,g39,g60,g84,g2560]) (c:=[6,0,0,0,266,6,522,774,6,0,1030,0,0,1290,1549,1549,0]) (by decide +kernel) (push w79 (push w50 (push w81 (push w39 (push w60 (push w84 (push w2560 emptyBook)))))))
def g2569 : Family := [[5,6,7,8],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w2569 : Wins g2569 := branching (S:=[g356,g2568,g1826,g1944,g2031,g2108,g2526,g2540,g2546,g2553,g2558,g2563,g2566]) (c:=[12,0,268,0,524,780,1036,1292,1548,0,1804,2060,2311,2572,2828,3084,0]) (by decide +kernel) (push w356 (push w2568 (push w1826 (push w1944 (push w2031 (push w2108 (push w2526 (push w2540 (push w2546 (push w2553 (push w2558 (push w2563 (push w2566 emptyBook)))))))))))))
def g2570 : Family := [[0,3,8],[5,6,7,8],[3,6],[0,2,6,10],[2,7,12],[10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w2570 : Wins g2570 := branching (S:=[g357,g1366,g1632,g1827,g1945,g2032,g2109,g2527,g2541,g2547,g2554,g2559,g2564,g2567,g2569]) (c:=[3,0,263,518,771,1027,1283,1539,1795,0,2051,2307,2567,2819,3075,3331,3587]) (by decide +kernel) (push w357 (push w1366 (push w1632 (push w1827 (push w1945 (push w2032 (push w2109 (push w2527 (push w2541 (push w2547 (push w2554 (push w2559 (push w2564 (push w2567 (push w2569 emptyBook)))))))))))))))
def g2571 : Family := [[3,9],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w2571 : Wins g2571 := branching (S:=[g19,g2,g1594,g42,g43,g44,g45,g46]) (c:=[0,0,0,9,265,0,0,0,0,515,0,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w19 (push w2 (push w1594 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g2572 : Family := [[0,2,6],[11,12],[4,12,16],[13,14,15,16]]
theorem w2572 : Wins g2572 := branching (S:=[g184,g1255,g1433,g1741,g2520,g1684,g1688,g1691,g1680]) (c:=[12,0,268,0,524,0,780,0,0,0,0,524,1035,1292,1548,1804,2060]) (by decide +kernel) (push w184 (push w1255 (push w1433 (push w1741 (push w2520 (push w1684 (push w1688 (push w1691 (push w1680 emptyBook)))))))))
def g2573 : Family := [[3,6,9],[9,12],[4,12,16],[13,14,15,16]]
theorem w2573 : Wins g2573 := branching (S:=[g19,g1248,g1247,g42,g43,g44,g45,g1252]) (c:=[0,0,0,9,268,0,9,0,0,524,0,0,777,1033,1289,1545,1804]) (by decide +kernel) (push w19 (push w1248 (push w1247 (push w42 (push w43 (push w44 (push w45 (push w1252 emptyBook))))))))
def g2574 : Family := [[3,6,9],[9,11],[13,14,15]]
theorem w2574 : Wins g2574 := branching (S:=[g0,g1293,g10,g12,g14]) (c:=[0,0,0,9,0,0,9,0,0,267,0,9,0,521,777,1033,0]) (by decide +kernel) (push w0 (push w1293 (push w10 (push w12 (push w14 emptyBook)))))
def g2575 : Family := [[3,6,9],[9,11],[4,16],[13,14,15,16]]
theorem w2575 : Wins g2575 := branching (S:=[g42,g1800,g2437,g1598,g1599,g1600,g2574]) (c:=[0,0,0,9,272,0,9,0,0,523,0,9,0,777,1033,1289,1540]) (by decide +kernel) (push w42 (push w1800 (push w2437 (push w1598 (push w1599 (push w1600 (push w2574 emptyBook)))))))
def g2576 : Family := [[3,6,9],[9,11,12],[4,12,16],[14,15,16]]
theorem w2576 : Wins g2576 := branching (S:=[g43,g1801,g1263,g1598,g1373,g1264]) (c:=[0,0,0,9,268,0,9,0,0,524,0,9,777,0,1040,1040,1292]) (by decide +kernel) (push w43 (push w1801 (push w1263 (push w1598 (push w1373 (push w1264 emptyBook))))))
def g2577 : Family := [[3,6,9],[9,11,12],[4,12,16],[13,15,16]]
theorem w2577 : Wins g2577 := branching (S:=[g44,g1802,g1266,g1599,g1373,g1267]) (c:=[0,0,0,9,268,0,9,0,0,524,0,9,777,1040,0,1040,1292]) (by decide +kernel) (push w44 (push w1802 (push w1266 (push w1599 (push w1373 (push w1267 emptyBook))))))
def g2578 : Family := [[3,6,9],[9,11,12],[4,12,16],[13,14,16]]
theorem w2578 : Wins g2578 := branching (S:=[g45,g1803,g1269,g1600,g1373,g1270]) (c:=[0,0,0,9,268,0,9,0,0,524,0,9,777,1040,1040,0,1292]) (by decide +kernel) (push w45 (push w1803 (push w1269 (push w1600 (push w1373 (push w1270 emptyBook))))))
def g2579 : Family := [[3,6,9],[9,11,12],[4,12],[13,14,15]]
theorem w2579 : Wins g2579 := branching (S:=[g46,g1252,g1293,g2574,g1264,g1267,g1270]) (c:=[0,0,0,9,268,0,9,0,0,524,0,268,772,1036,1292,1548,0]) (by decide +kernel) (push w46 (push w1252 (push w1293 (push w2574 (push w1264 (push w1267 (push w1270 emptyBook)))))))
def g2580 : Family := [[0,3],[3,6,9],[0,2,6],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w2580 : Wins g2580 := branching (S:=[g336,g1333,g1595,g1804,g2571,g2572,g2573,g2575,g2576,g2577,g2578,g2579]) (c:=[3,0,256,512,768,0,1024,0,0,1283,0,1536,1792,2048,2304,2560,2816]) (by decide +kernel) (push w336 (push w1333 (push w1595 (push w1804 (push w2571 (push w2572 (push w2573 (push w2575 (push w2576 (push w2577 (push w2578 (push w2579 emptyBook))))))))))))
def g2581 : Family := [[2,6],[9,12],[4,8,12,16],[13,14,15,16]]
theorem w2581 : Wins g2581 := branching (S:=[g1306,g184,g405,g215,g216,g217,g218]) (c:=[0,0,6,0,268,0,2,0,268,268,0,0,521,780,1036,1292,1548]) (by decide +kernel) (push w1306 (push w184 (push w405 (push w215 (push w216 (push w217 (push w218 emptyBook)))))))
def g2582 : Family := [[3,8],[4,8,12,16],[13,14,15,16]]
theorem w2582 : Wins g2582 := branching (S:=[g3,g19,g5,g6,g7,g0]) (c:=[0,0,0,8,8,0,0,0,259,0,0,0,8,520,776,1032,1288]) (by decide +kernel) (push w3 (push w19 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g2583 : Family := [[0,3,8],[0,2],[4,8,12,16],[13,14,15,16]]
theorem w2583 : Wins g2583 := branching (S:=[g2582,g18,g1,g19,g20,g23,g24,g25,g26]) (c:=[2,0,256,256,512,0,0,0,768,0,0,0,1024,1280,1536,1792,2048]) (by decide +kernel) (push w2582 (push w18 (push w1 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g2584 : Family := [[0,3,8],[3,6],[0,2,6],[13,14,15,16]]
theorem w2584 : Wins g2584 := branching (S:=[g184,g1344,g1613,g1741,g1433,g1684,g1688,g1691,g1680]) (c:=[3,0,262,518,0,0,771,0,1027,0,0,0,0,1283,1539,1795,2051]) (by decide +kernel) (push w184 (push w1344 (push w1613 (push w1741 (push w1433 (push w1684 (push w1688 (push w1691 (push w1680 emptyBook)))))))))
def g2585 : Family := [[3,8]]
theorem w2585 : Wins g2585 := branching (S:=[[]]) (c:=[0,0,0,8,0,0,0,0,3,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g2586 : Family := [[0,3,8],[0,2,6]]
theorem w2586 : Wins g2586 := branching (S:=[g2585,[]]) (c:=[2,0,256,256,0,0,256,0,256,0,0,0,0,0,0,0,0]) (by decide +kernel) (push w2585 (push noGoals emptyBook))
def g2587 : Family := [[0,3,8],[0,2,6],[4,8,12,16],[14,15,16]]
theorem w2587 : Wins g2587 := branching (S:=[g215,g23,g11,g43,g62,g2586,g69]) (c:=[8,0,256,256,512,0,256,0,768,0,0,0,1024,0,1296,1296,1536]) (by decide +kernel) (push w215 (push w23 (push w11 (push w43 (push w62 (push w2586 (push w69 emptyBook)))))))
def g2588 : Family := [[0,3,8],[0,2,6],[4,8,12,16],[13,15,16]]
theorem w2588 : Wins g2588 := branching (S:=[g216,g24,g13,g44,g63,g2586,g73]) (c:=[8,0,256,256,512,0,256,0,768,0,0,0,1024,1296,0,1296,1536]) (by decide +kernel) (push w216 (push w24 (push w13 (push w44 (push w63 (push w2586 (push w73 emptyBook)))))))
def g2589 : Family := [[0,3,8],[0,2,6],[4,8,12,16],[13,14,16]]
theorem w2589 : Wins g2589 := branching (S:=[g217,g25,g15,g45,g64,g2586,g76]) (c:=[8,0,256,256,512,0,256,0,768,0,0,0,1024,1296,1296,0,1536]) (by decide +kernel) (push w217 (push w25 (push w15 (push w45 (push w64 (push w2586 (push w76 emptyBook)))))))
def g2590 : Family := [[0,3,8],[0,2,6],[4,8,12],[13,14,15]]
theorem w2590 : Wins g2590 := branching (S:=[g218,g26,g1680,g46,g69,g73,g76]) (c:=[8,0,256,256,520,0,256,0,768,0,0,0,520,1024,1280,1536,0]) (by decide +kernel) (push w218 (push w26 (push w1680 (push w46 (push w69 (push w73 (push w76 emptyBook)))))))
def g2591 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,12],[4,8,12,16],[13,14,15,16]]
theorem w2591 : Wins g2591 := branching (S:=[g2581,g1370,g1669,g1829,g2583,g2573,g2584,g1948,g2587,g2588,g2589,g2590]) (c:=[3,0,256,521,777,0,1033,0,1280,1548,0,0,1801,2057,2313,2569,2825]) (by decide +kernel) (push w2581 (push w1370 (push w1669 (push w1829 (push w2583 (push w2573 (push w2584 (push w1948 (push w2587 (push w2588 (push w2589 (push w2590 emptyBook))))))))))))
def g2592 : Family := [[0,3,8],[0,2,6],[4,8,16],[14,15,16]]
theorem w2592 : Wins g2592 := branching (S:=[g215,g62,g1684,g1598,g2586,g1957]) (c:=[8,0,256,256,520,0,256,0,768,0,0,0,0,0,1040,1040,1288]) (by decide +kernel) (push w215 (push w62 (push w1684 (push w1598 (push w2586 (push w1957 emptyBook))))))
def g2593 : Family := [[0,3,8],[0,2,6],[4,8,16],[13,15,16]]
theorem w2593 : Wins g2593 := branching (S:=[g216,g63,g1688,g1599,g2586,g1960]) (c:=[8,0,256,256,520,0,256,0,768,0,0,0,0,1040,0,1040,1288]) (by decide +kernel) (push w216 (push w63 (push w1688 (push w1599 (push w2586 (push w1960 emptyBook))))))
def g2594 : Family := [[0,3,8],[0,2,6],[4,8,16],[13,14,16]]
theorem w2594 : Wins g2594 := branching (S:=[g217,g64,g1691,g1600,g2586,g1963]) (c:=[8,0,256,256,520,0,256,0,768,0,0,0,0,1040,1040,0,1288]) (by decide +kernel) (push w217 (push w64 (push w1691 (push w1600 (push w2586 (push w1963 emptyBook))))))
def g2595 : Family := [[3,6],[0,2,6],[13,14,15]]
theorem w2595 : Wins g2595 := branching (S:=[g0,g1487,g10,g12,g14]) (c:=[6,0,6,6,0,0,259,0,0,0,0,0,0,518,774,1030,0]) (by decide +kernel) (push w0 (push w1487 (push w10 (push w12 (push w14 emptyBook)))))
def g2596 : Family := [[3,6,9],[0,2,6],[9,11],[13,14,15]]
theorem w2596 : Wins g2596 := branching (S:=[g54,g1680,g1487,g2595,g1957,g1960,g1963]) (c:=[6,0,6,265,0,0,521,0,0,779,0,265,0,1033,1289,1545,0]) (by decide +kernel) (push w54 (push w1680 (push w1487 (push w2595 (push w1957 (push w1960 (push w1963 emptyBook)))))))
def g2597 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11],[4,8,16],[13,14,15,16]]
theorem w2597 : Wins g2597 := branching (S:=[g411,g1372,g1683,g1831,g2052,g2575,g2548,g1948,g2592,g2593,g2594,g2596]) (c:=[3,0,256,521,776,0,1033,0,1280,1547,0,1801,0,2057,2313,2569,2824]) (by decide +kernel) (push w411 (push w1372 (push w1683 (push w1831 (push w2052 (push w2575 (push w2548 (push w1948 (push w2592 (push w2593 (push w2594 (push w2596 emptyBook))))))))))))
def g2598 : Family := [[3,9],[9,11,12]]
theorem w2598 : Wins g2598 := branching (S:=[[],g128]) (c:=[0,0,0,9,0,0,0,0,0,259,0,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g2599 : Family := [[0,2,6],[11,12]]
theorem w2599 : Wins g2599 := branching (S:=[g128,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,268,267,0,0,0,0]) (by decide +kernel) (push w128 (push w1671 emptyBook))
end StripBook.Higher.Jagged.Sharp
