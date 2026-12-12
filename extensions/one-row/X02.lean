import X01
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g400 : Family := [[5,6,7,8],[2,6],[4,7,13],[13,14,15]]
theorem w400 : Wins g400 := branching (S:=[g60,g228,g397,g328,g399]) (c:=[0,0,6,0,269,6,514,774,6,0,0,0,0,1030,269,269,0]) (by decide +kernel) (push w60 (push w228 (push w397 (push w328 (push w399 emptyBook)))))
def g401 : Family := [[5,6,7,8],[2,6],[2,7,12],[9,11,12],[4,7,13],[4,8,12,16],[13,14,15,16]]
theorem w401 : Wins g401 := branching (S:=[g61,g219,g237,g271,g305,g336,g347,g378,g381,g392,g396,g400]) (c:=[0,0,6,0,263,519,770,1026,1287,1548,0,1548,1794,2055,2306,2562,2828]) (by decide +kernel) (push w61 (push w219 (push w237 (push w271 (push w305 (push w336 (push w347 (push w378 (push w381 (push w392 (push w396 (push w400 emptyBook))))))))))))
def g402 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,12],[4,7,10,13],[4,8,12,16],[13,14,15,16]]
theorem w402 : Wins g402 := branching (S:=[g51,g212,g238,g261,g294,g335,g348,g347,g349,g351,g353,g355,g356]) (c:=[0,0,10,0,266,519,778,1036,1292,1546,1804,0,2058,2314,2570,2826,3084]) (by decide +kernel) (push w51 (push w212 (push w238 (push w261 (push w294 (push w335 (push w348 (push w347 (push w349 (push w351 (push w353 (push w355 (push w356 emptyBook)))))))))))))
def g403 : Family := [[3,6,9],[2,6,10],[9,10,11],[13,14,15,16]]
theorem w403 : Wins g403 := branching (S:=[g98,g104,g142,g152,g158,g166,g167,g168,g169]) (c:=[0,0,6,6,0,0,265,0,0,518,774,1033,0,1286,1542,1798,2054]) (by decide +kernel) (push w98 (push w104 (push w142 (push w152 (push w158 (push w166 (push w167 (push w168 (push w169 emptyBook)))))))))
def g404 : Family := [[2,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w404 : Wins g404 := branching (S:=[g20,g9,g42,g55,g62,g63,g64,g65]) (c:=[0,0,10,0,266,0,0,0,522,10,770,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w55 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g405 : Family := [[2,6],[4,8,16],[13,14,15,16]]
theorem w405 : Wins g405 := branching (S:=[g20,g213,g65]) (c:=[0,0,6,0,272,0,2,0,272,0,0,0,0,272,272,272,514]) (by decide +kernel) (push w20 (push w213 (push w65 emptyBook)))
def g406 : Family := [[2,6,10],[10,11],[4,8,16],[13,14,15,16]]
theorem w406 : Wins g406 := branching (S:=[g20,g9,g42,g405,g62,g63,g64,g65]) (c:=[0,0,10,0,266,0,10,0,522,0,779,10,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w405 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g407 : Family := [[9,11],[14,15]]
theorem w407 : Wins g407 := branching (S:=[g10,g4]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,0,271,270,0]) (by decide +kernel) (push w10 (push w4 emptyBook))
def g408 : Family := [[9,11],[13,15]]
theorem w408 : Wins g408 := branching (S:=[g12,g4]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,271,0,269,0]) (by decide +kernel) (push w12 (push w4 emptyBook))
def g409 : Family := [[9,11],[13,14]]
theorem w409 : Wins g409 := branching (S:=[g14,g4]) (c:=[0,0,0,0,0,0,0,0,0,11,0,9,0,270,269,0,0]) (by decide +kernel) (push w14 (push w4 emptyBook))
def g410 : Family := [[9,11],[4,8],[13,14,15]]
theorem w410 : Wins g410 := branching (S:=[g54,g65,g407,g408,g409]) (c:=[0,0,0,0,8,0,0,0,4,267,0,265,0,516,772,1028,0]) (by decide +kernel) (push w54 (push w65 (push w407 (push w408 (push w409 emptyBook)))))
def g411 : Family := [[2,6],[9,11],[4,8,16],[13,14,15,16]]
theorem w411 : Wins g411 := branching (S:=[g55,g214,g405,g410]) (c:=[0,0,6,0,272,0,2,0,272,523,0,521,0,272,272,272,770]) (by decide +kernel) (push w55 (push w214 (push w405 (push w410 emptyBook))))
def g412 : Family := [[2,6,10],[9,10],[4,8,16],[13,14,15,16]]
theorem w412 : Wins g412 := branching (S:=[g20,g9,g42,g405,g62,g63,g64,g65]) (c:=[0,0,10,0,266,0,10,0,522,10,777,0,0,1034,1290,1546,1802]) (by decide +kernel) (push w20 (push w9 (push w42 (push w405 (push w62 (push w63 (push w64 (push w65 emptyBook))))))))
def g413 : Family := [[4,8],[14,15]]
theorem w413 : Wins g413 := branching (S:=[g10,g240]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w240 emptyBook))
def g414 : Family := [[2,6,10],[9,10,11],[4,8,16],[14,15,16]]
theorem w414 : Wins g414 := branching (S:=[g62,g185,g214,g413]) (c:=[0,0,10,0,272,0,10,0,272,10,528,10,0,0,272,272,778]) (by decide +kernel) (push w62 (push w185 (push w214 (push w413 emptyBook))))
def g415 : Family := [[4,8],[13,15]]
theorem w415 : Wins g415 := branching (S:=[g12,g240]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w240 emptyBook))
def g416 : Family := [[2,6,10],[9,10,11],[4,8,16],[13,15,16]]
theorem w416 : Wins g416 := branching (S:=[g63,g185,g214,g415]) (c:=[0,0,10,0,272,0,10,0,272,10,528,10,0,272,0,272,778]) (by decide +kernel) (push w63 (push w185 (push w214 (push w415 emptyBook))))
def g417 : Family := [[4,8],[13,14]]
theorem w417 : Wins g417 := branching (S:=[g14,g240]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w240 emptyBook))
def g418 : Family := [[2,6,10],[9,10,11],[4,8,16],[13,14,16]]
theorem w418 : Wins g418 := branching (S:=[g64,g185,g214,g417]) (c:=[0,0,10,0,272,0,10,0,272,10,528,10,0,272,272,0,778]) (by decide +kernel) (push w64 (push w185 (push w214 (push w417 emptyBook))))
def g419 : Family := [[10,11],[13,14,15]]
theorem w419 : Wins g419 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,266,522,778,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g420 : Family := [[9,10,11],[14,15]]
theorem w420 : Wins g420 := branching (S:=[g10,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,0,271,270,0]) (by decide +kernel) (push w10 (push w165 emptyBook))
def g421 : Family := [[9,10,11],[13,15]]
theorem w421 : Wins g421 := branching (S:=[g12,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,271,0,269,0]) (by decide +kernel) (push w12 (push w165 emptyBook))
def g422 : Family := [[9,10,11],[13,14]]
theorem w422 : Wins g422 := branching (S:=[g14,g165]) (c:=[0,0,0,0,0,0,0,0,0,10,9,9,0,270,269,0,0]) (by decide +kernel) (push w14 (push w165 emptyBook))
def g423 : Family := [[3,6,9],[2,6,10],[9,10,11],[13,14,15]]
theorem w423 : Wins g423 := branching (S:=[g169,g341,g419,g54,g188,g420,g421,g422]) (c:=[0,0,6,6,0,0,265,0,0,518,774,1033,0,1286,1542,1798,0]) (by decide +kernel) (push w169 (push w341 (push w419 (push w54 (push w188 (push w420 (push w421 (push w422 emptyBook))))))))
def g424 : Family := [[3,8],[3,6,9],[2,6,10],[9,10,11],[4,8,16],[13,14,15,16]]
theorem w424 : Wins g424 := branching (S:=[g66,g170,g403,g404,g337,g406,g411,g412,g414,g416,g418,g423]) (c:=[0,0,3,264,520,0,771,0,1027,1283,1539,1795,0,2051,2307,2563,2824]) (by decide +kernel) (push w66 (push w170 (push w403 (push w404 (push w337 (push w406 (push w411 (push w412 (push w414 (push w416 (push w418 (push w423 emptyBook))))))))))))
def g425 : Family := [[2,6,10],[10,11,12]]
theorem w425 : Wins g425 := branching (S:=[[],g128]) (c:=[0,0,10,0,0,0,10,0,0,0,258,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g426 : Family := [[2,6,10],[9,10,12]]
theorem w426 : Wins g426 := branching (S:=[[],g252]) (c:=[0,0,10,0,0,0,10,0,0,10,258,0,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w252 emptyBook))
def g427 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[15,16]]
theorem w427 : Wins g427 := branching (S:=[g67,g186,g425,g379,g426,g185,g241]) (c:=[0,0,10,0,272,0,10,0,272,528,784,1040,1296,0,0,272,1551]) (by decide +kernel) (push w67 (push w186 (push w425 (push w379 (push w426 (push w185 (push w241 emptyBook)))))))
def g428 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[14,16]]
theorem w428 : Wins g428 := branching (S:=[g68,g186,g425,g379,g426,g185,g241]) (c:=[0,0,10,0,272,0,10,0,272,528,784,1040,1296,0,272,0,1550]) (by decide +kernel) (push w68 (push w186 (push w425 (push w379 (push w426 (push w185 (push w241 emptyBook)))))))
def g429 : Family := [[2,6,10],[9,10,11,12],[4,8,12],[14,15]]
theorem w429 : Wins g429 := branching (S:=[g69,g222,g380,g413,g241]) (c:=[0,0,10,0,268,0,10,0,268,10,524,10,778,0,1039,1038,0]) (by decide +kernel) (push w69 (push w222 (push w380 (push w413 (push w241 emptyBook)))))
def g430 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10],[4,8,12,16],[14,15,16]]
theorem w430 : Wins g430 := branching (S:=[g70,g223,g242,g285,g320,g338,g351,g381,g414,g427,g428,g429]) (c:=[0,0,7,0,263,519,778,1034,1287,1546,1799,1546,2055,0,2311,2567,2823]) (by decide +kernel) (push w70 (push w223 (push w242 (push w285 (push w320 (push w338 (push w351 (push w381 (push w414 (push w427 (push w428 (push w429 emptyBook))))))))))))
def g431 : Family := [[5,6,7,8],[6,10]]
theorem w431 : Wins g431 := branching (S:=[[],g80]) (c:=[0,0,0,0,0,6,266,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w80 emptyBook))
def g432 : Family := [[7,8]]
theorem w432 : Wins g432 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,8,7,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g433 : Family := [[6,7,8],[2,6,10]]
theorem w433 : Wins g433 := branching (S:=[[],g432]) (c:=[0,0,6,0,0,0,258,6,6,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w432 emptyBook))
def g434 : Family := [[9,10,11,12],[4,12,16]]
theorem w434 : Wins g434 := branching (S:=[[],g165]) (c:=[0,0,0,0,12,0,0,0,0,12,12,12,260,0,0,0,12]) (by decide +kernel) (push noGoals (push w165 emptyBook))
def g435 : Family := [[5,7,8],[9,10,11,12],[4,8,12,16]]
theorem w435 : Wins g435 := branching (S:=[g89,g434,g143,g56,g159,g165]) (c:=[0,0,0,0,8,8,0,8,261,520,776,1032,1288,0,0,0,8]) (by decide +kernel) (push w89 (push w434 (push w143 (push w56 (push w159 (push w165 emptyBook))))))
def g436 : Family := [[5,6,7],[9,10,11]]
theorem w436 : Wins g436 := branching (S:=[g165,g83]) (c:=[0,0,0,0,0,6,5,5,0,266,265,265,0,0,0,0,0]) (by decide +kernel) (push w165 (push w83 emptyBook))
def g437 : Family := [[5,6,7,8],[9,10,11],[4,8,16]]
theorem w437 : Wins g437 := branching (S:=[g165,g436,g389]) (c:=[0,0,0,0,8,8,8,8,260,522,521,521,0,0,0,0,8]) (by decide +kernel) (push w165 (push w436 (push w389 emptyBook)))
def g438 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,8,12,16]]
theorem w438 : Wins g438 := branching (S:=[g431,g229,g433,g435,g323,g343,g390,g437]) (c:=[0,0,12,0,268,524,770,1036,1292,268,1538,268,1794,0,0,0,268]) (by decide +kernel) (push w431 (push w229 (push w433 (push w435 (push w323 (push w343 (push w390 (push w437 emptyBook))))))))
def g439 : Family := [[5,7,8],[13,15]]
theorem w439 : Wins g439 := branching (S:=[g12,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w80 emptyBook))
def g440 : Family := [[5,6,7,8],[2,6,10],[4,7,10]]
theorem w440 : Wins g440 := branching (S:=[g48,g78,g80,g33,g398]) (c:=[0,0,10,0,10,262,522,778,262,0,1030,0,0,0,0,0,0]) (by decide +kernel) (push w48 (push w78 (push w80 (push w33 (push w398 emptyBook)))))
def g441 : Family := [[5,6,7,8],[2,6,10],[4,7,10,13],[13,15]]
theorem w441 : Wins g441 := branching (S:=[g85,g229,g433,g439,g323,g343,g228,g440]) (c:=[0,0,6,0,269,525,778,1037,1293,0,1549,0,0,1807,0,269,0]) (by decide +kernel) (push w85 (push w229 (push w433 (push w439 (push w323 (push w343 (push w228 (push w440 emptyBook))))))))
def g442 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,15,16]]
theorem w442 : Wins g442 := branching (S:=[g74,g225,g243,g287,g324,g339,g353,g392,g416,g427,g438,g441]) (c:=[0,0,7,0,263,519,778,1036,1287,1546,1794,1546,2055,2311,0,2573,2828]) (by decide +kernel) (push w74 (push w225 (push w243 (push w287 (push w324 (push w339 (push w353 (push w392 (push w416 (push w427 (push w438 (push w441 emptyBook))))))))))))
def g443 : Family := [[5,7,8],[13,14]]
theorem w443 : Wins g443 := branching (S:=[g14,g80]) (c:=[0,0,0,0,0,7,0,5,5,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w80 emptyBook))
def g444 : Family := [[5,6,7,8],[2,6,10],[4,7,10,13],[13,14]]
theorem w444 : Wins g444 := branching (S:=[g86,g229,g433,g443,g323,g343,g228,g440]) (c:=[0,0,6,0,269,525,778,1037,1293,0,1549,0,0,1806,269,0,0]) (by decide +kernel) (push w86 (push w229 (push w433 (push w443 (push w323 (push w343 (push w228 (push w440 emptyBook))))))))
def g445 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12,16],[13,14,16]]
theorem w445 : Wins g445 := branching (S:=[g77,g227,g244,g289,g326,g340,g355,g396,g418,g428,g438,g444]) (c:=[0,0,7,0,263,519,778,1036,1287,1546,1794,1546,2055,2311,2573,0,2828]) (by decide +kernel) (push w77 (push w227 (push w244 (push w289 (push w326 (push w340 (push w355 (push w396 (push w418 (push w428 (push w438 (push w444 emptyBook))))))))))))
def g446 : Family := [[2,6,10],[9,10,11],[4,8],[13,14,15]]
theorem w446 : Wins g446 := branching (S:=[g65,g220,g410,g413,g415,g417]) (c:=[0,0,10,0,264,0,10,0,260,10,514,10,0,778,1034,1290,0]) (by decide +kernel) (push w65 (push w220 (push w410 (push w413 (push w415 (push w417 emptyBook))))))
def g447 : Family := [[5,6,7,8],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w447 : Wins g447 := branching (S:=[g87,g230,g245,g291,g329,g344,g356,g400,g446,g429,g441,g444]) (c:=[0,0,12,0,268,519,778,1036,1292,1548,1804,1548,2055,2311,2572,2828,0]) (by decide +kernel) (push w87 (push w230 (push w245 (push w291 (push w329 (push w344 (push w356 (push w400 (push w446 (push w429 (push w441 (push w444 emptyBook))))))))))))
def g448 : Family := [[3,8],[5,6,7,8],[3,6,9],[2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w448 : Wins g448 := branching (S:=[g88,g183,g231,g246,g292,g330,g345,g357,g401,g402,g424,g430,g442,g445,g447]) (c:=[0,0,3,264,515,771,1027,1283,1539,1795,2051,2307,2567,2819,3075,3331,3587]) (by decide +kernel) (push w88 (push w183 (push w231 (push w246 (push w292 (push w330 (push w345 (push w357 (push w401 (push w402 (push w424 (push w430 (push w442 (push w445 (push w447 emptyBook)))))))))))))))
def g449 : Family := [[6,11,16],[8,12,16],[13,14,15,16]]
theorem w449 : Wins g449 := branching (S:=[[],g16]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,16,16,16,16,262]) (by decide +kernel) (push noGoals (push w16 emptyBook))
def g450 : Family := [[5,9],[9,10,11,12]]
theorem w450 : Wins g450 := branching (S:=[[],g143]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w143 emptyBook))
def g451 : Family := [[10,12]]
theorem w451 : Wins g451 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g452 : Family := [[10,11]]
theorem w452 : Wins g452 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,11,10,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g453 : Family := [[10,11,12],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w453 : Wins g453 := branching (S:=[g143,g1,g451,g452,g16]) (c:=[0,0,0,0,0,0,16,0,16,0,267,528,784,16,16,16,1035]) (by decide +kernel) (push w143 (push w1 (push w451 (push w452 (push w16 emptyBook)))))
def g454 : Family := [[5,9],[9,10,12]]
theorem w454 : Wins g454 := branching (S:=[[],g451]) (c:=[0,0,0,0,0,9,0,0,0,261,9,0,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w451 emptyBook))
def g455 : Family := [[5,9],[9,10,11]]
theorem w455 : Wins g455 := branching (S:=[[],g452]) (c:=[0,0,0,0,0,9,0,0,0,261,9,9,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g456 : Family := [[6,11],[13,14,15]]
theorem w456 : Wins g456 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,262,518,774,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g457 : Family := [[8,12]]
theorem w457 : Wins g457 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g458 : Family := [[8,12],[14,15]]
theorem w458 : Wins g458 := branching (S:=[g10,g457]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,0,271,270,0]) (by decide +kernel) (push w10 (push w457 emptyBook))
def g459 : Family := [[8,12],[13,15]]
theorem w459 : Wins g459 := branching (S:=[g12,g457]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,271,0,269,0]) (by decide +kernel) (push w12 (push w457 emptyBook))
def g460 : Family := [[8,12],[13,14]]
theorem w460 : Wins g460 := branching (S:=[g14,g457]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,270,269,0,0]) (by decide +kernel) (push w14 (push w457 emptyBook))
def g461 : Family := [[6,11],[8,12],[13,14,15]]
theorem w461 : Wins g461 := branching (S:=[g16,g456,g458,g459,g460]) (c:=[0,0,0,0,0,0,11,0,268,0,0,6,264,518,774,1030,0]) (by decide +kernel) (push w16 (push w456 (push w458 (push w459 (push w460 emptyBook)))))
def g462 : Family := [[5,9],[9,10,11,12],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w462 : Wins g462 := branching (S:=[g449,g450,g453,g454,g455,g461]) (c:=[0,0,0,0,0,9,272,0,272,517,9,784,1040,272,272,272,1289]) (by decide +kernel) (push w449 (push w450 (push w453 (push w454 (push w455 (push w461 emptyBook))))))
def g463 : Family := [[11,16],[4,8,12,16],[13,14,15,16]]
theorem w463 : Wins g463 := branching (S:=[[],g26]) (c:=[0,0,0,0,16,0,0,0,16,0,0,16,16,16,16,16,267]) (by decide +kernel) (push noGoals (push w26 emptyBook))
def g464 : Family := [[11,16]]
theorem w464 : Wins g464 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,11]) (by decide +kernel) (push noGoals emptyBook)
def g465 : Family := [[4,10,13],[11,16],[13,14,15,16]]
theorem w465 : Wins g465 := branching (S:=[g464,g92,g93,g39]) (c:=[0,0,0,0,13,0,0,0,0,0,13,272,0,528,272,272,779]) (by decide +kernel) (push w464 (push w92 (push w93 (push w39 emptyBook))))
def g466 : Family := [[6,8],[4,10,13],[6,11,16],[13,14,15,16]]
theorem w466 : Wins g466 := branching (S:=[g202,g465,g31,g32,g138,g36,g38,g39]) (c:=[0,0,0,0,6,0,264,0,518,0,774,518,0,1030,1286,1542,1798]) (by decide +kernel) (push w202 (push w465 (push w31 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g467 : Family := [[6,11,16],[4,12,16],[13,14,15,16]]
theorem w467 : Wins g467 := branching (S:=[[],g456]) (c:=[0,0,0,0,16,0,16,0,0,0,0,16,16,16,16,16,260]) (by decide +kernel) (push noGoals (push w456 emptyBook))
def g468 : Family := [[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w468 : Wins g468 := branching (S:=[[],g26]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,16,16,16,16,262]) (by decide +kernel) (push noGoals (push w26 emptyBook))
def g469 : Family := [[6,16],[4,8,12,16],[13,14,15,16]]
theorem w469 : Wins g469 := branching (S:=[[],g26]) (c:=[0,0,0,0,16,0,16,0,16,0,0,0,16,16,16,16,262]) (by decide +kernel) (push noGoals (push w26 emptyBook))
def g470 : Family := [[6,11,16],[4,8,16],[13,14,15,16]]
theorem w470 : Wins g470 := branching (S:=[[],g456]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,0,16,16,16,260]) (by decide +kernel) (push noGoals (push w456 emptyBook))
def g471 : Family := [[6,11,16],[4,8,12,16],[14,15,16]]
theorem w471 : Wins g471 := branching (S:=[[],g69]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,16,0,16,16,262]) (by decide +kernel) (push noGoals (push w69 emptyBook))
def g472 : Family := [[6,11,16],[4,8,12,16],[13,15,16]]
theorem w472 : Wins g472 := branching (S:=[[],g73]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,16,16,0,16,262]) (by decide +kernel) (push noGoals (push w73 emptyBook))
def g473 : Family := [[6,11,16],[4,8,12,16],[13,14,16]]
theorem w473 : Wins g473 := branching (S:=[[],g76]) (c:=[0,0,0,0,16,0,16,0,16,0,0,16,16,16,16,0,262]) (by decide +kernel) (push noGoals (push w76 emptyBook))
def g474 : Family := [[6,11],[4,8,12],[13,14,15]]
theorem w474 : Wins g474 := branching (S:=[g16,g26,g456,g69,g73,g76]) (c:=[0,0,0,0,6,0,267,0,516,0,0,262,516,774,1030,1286,0]) (by decide +kernel) (push w16 (push w26 (push w456 (push w69 (push w73 (push w76 emptyBook))))))
def g475 : Family := [[6,7,8],[7,12],[4,7,10,13],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w475 : Wins g475 := branching (S:=[g449,g463,g466,g467,g468,g469,g470,g471,g472,g473,g474]) (c:=[0,0,0,0,7,0,263,524,775,0,1031,1287,1543,1799,2055,2311,2567]) (by decide +kernel) (push w449 (push w463 (push w466 (push w467 (push w468 (push w469 (push w470 (push w471 (push w472 (push w473 (push w474 emptyBook)))))))))))
def g476 : Family := [[10,11,12],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w476 : Wins g476 := branching (S:=[g143,g18,g451,g20,g26]) (c:=[0,0,0,0,16,0,0,0,16,0,267,528,779,16,16,16,1035]) (by decide +kernel) (push w143 (push w18 (push w451 (push w20 (push w26 emptyBook)))))
def g477 : Family := [[5,9],[9,11,12]]
theorem w477 : Wins g477 := branching (S:=[[],g128]) (c:=[0,0,0,0,0,9,0,0,0,261,0,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w128 emptyBook))
def g478 : Family := [[5,9],[13,14,15]]
theorem w478 : Wins g478 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,261,517,773,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g479 : Family := [[5,9],[4,8,12],[13,14,15]]
theorem w479 : Wins g479 := branching (S:=[g16,g26,g478,g69,g73,g76]) (c:=[0,0,0,0,5,265,0,0,516,261,0,0,516,773,1029,1285,0]) (by decide +kernel) (push w16 (push w26 (push w478 (push w69 (push w73 (push w76 emptyBook))))))
def g480 : Family := [[5,9],[9,10,11,12],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w480 : Wins g480 := branching (S:=[g450,g463,g476,g477,g454,g455,g479]) (c:=[0,0,0,0,16,265,0,0,16,517,784,1040,1296,16,16,16,1547]) (by decide +kernel) (push w450 (push w463 (push w476 (push w477 (push w454 (push w455 (push w479 emptyBook)))))))
def g481 : Family := [[6,11,16]]
theorem w481 : Wins g481 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,0,0,0,6]) (by decide +kernel) (push noGoals emptyBook)
def g482 : Family := [[6,16]]
theorem w482 : Wins g482 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,6]) (by decide +kernel) (push noGoals emptyBook)
def g483 : Family := [[6,11,16],[14,15,16]]
theorem w483 : Wins g483 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,0,16,16,262]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g484 : Family := [[6,11]]
theorem w484 : Wins g484 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g485 : Family := [[10,13],[6,11,16],[13,14,15,16]]
theorem w485 : Wins g485 := branching (S:=[g464,g481,g482,g483,g484]) (c:=[0,0,0,0,0,0,13,0,0,0,269,525,0,778,269,269,1037]) (by decide +kernel) (push w464 (push w481 (push w482 (push w483 (push w484 emptyBook)))))
def g486 : Family := [[4,10,13],[6,11,16],[13,14,15,16]]
theorem w486 : Wins g486 := branching (S:=[g481,g92,g93,g484]) (c:=[0,0,0,0,13,0,272,0,0,0,13,272,0,528,13,13,781]) (by decide +kernel) (push w481 (push w92 (push w93 (push w484 emptyBook))))
def g487 : Family := [[4,13],[6,11,16],[13,14,15,16]]
theorem w487 : Wins g487 := branching (S:=[g481,g464,g482,g483,g484]) (c:=[0,0,0,0,13,0,269,0,0,0,0,525,0,772,13,13,1037]) (by decide +kernel) (push w481 (push w464 (push w482 (push w483 (push w484 emptyBook)))))
def g488 : Family := [[4,10,13],[6,16],[13,14,15,16]]
theorem w488 : Wins g488 := branching (S:=[g482,g92,g93,g39]) (c:=[0,0,0,0,13,0,272,0,0,0,13,0,0,528,272,272,774]) (by decide +kernel) (push w482 (push w92 (push w93 (push w39 emptyBook))))
def g489 : Family := [[6,11],[14,15]]
theorem w489 : Wins g489 := branching (S:=[g10,g484]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,0,271,270,0]) (by decide +kernel) (push w10 (push w484 emptyBook))
def g490 : Family := [[4,10],[6,11,16],[14,15,16]]
theorem w490 : Wins g490 := branching (S:=[g483,g93,g489]) (c:=[0,0,0,0,10,0,272,0,0,0,4,272,0,0,272,272,516]) (by decide +kernel) (push w483 (push w93 (push w489 emptyBook)))
def g491 : Family := [[4,10,13],[6,11,16],[13,15,16]]
theorem w491 : Wins g491 := branching (S:=[g481,g92,g93,g484]) (c:=[0,0,0,0,13,0,272,0,0,0,13,272,0,528,0,13,781]) (by decide +kernel) (push w481 (push w92 (push w93 (push w484 emptyBook))))
def g492 : Family := [[4,10,13],[6,11,16],[13,14,16]]
theorem w492 : Wins g492 := branching (S:=[g481,g92,g93,g484]) (c:=[0,0,0,0,13,0,272,0,0,0,13,272,0,528,13,0,781]) (by decide +kernel) (push w481 (push w92 (push w93 (push w484 emptyBook))))
def g493 : Family := [[4,10,13],[6,11],[13,14,15]]
theorem w493 : Wins g493 := branching (S:=[g484,g39,g489]) (c:=[0,0,0,0,13,0,267,0,0,0,13,262,0,516,13,13,0]) (by decide +kernel) (push w484 (push w39 (push w489 emptyBook)))
def g494 : Family := [[5,6,8],[5,9],[4,10,13],[6,11,16],[13,14,15,16]]
theorem w494 : Wins g494 := branching (S:=[g485,g466,g465,g486,g487,g488,g490,g491,g492,g493]) (c:=[0,0,0,0,5,265,517,0,773,773,1029,1285,0,1541,1797,2053,2309]) (by decide +kernel) (push w485 (push w466 (push w465 (push w486 (push w487 (push w488 (push w490 (push w491 (push w492 (push w493 emptyBook))))))))))
def g495 : Family := [[10,11,12],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w495 : Wins g495 := branching (S:=[g143,g19,g451,g452,g46]) (c:=[0,0,0,0,16,0,16,0,0,0,267,528,784,16,16,16,1035]) (by decide +kernel) (push w143 (push w19 (push w451 (push w452 (push w46 emptyBook)))))
def g496 : Family := [[6,11],[13,15]]
theorem w496 : Wins g496 := branching (S:=[g12,g484]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,271,0,269,0]) (by decide +kernel) (push w12 (push w484 emptyBook))
def g497 : Family := [[6,11],[13,14]]
theorem w497 : Wins g497 := branching (S:=[g14,g484]) (c:=[0,0,0,0,0,0,11,0,0,0,0,6,0,270,269,0,0]) (by decide +kernel) (push w14 (push w484 emptyBook))
def g498 : Family := [[6,11],[4,12],[13,14,15]]
theorem w498 : Wins g498 := branching (S:=[g456,g46,g489,g496,g497]) (c:=[0,0,0,0,12,0,267,0,0,0,0,262,4,516,772,1028,0]) (by decide +kernel) (push w456 (push w46 (push w489 (push w496 (push w497 emptyBook)))))
def g499 : Family := [[5,9],[9,10,11,12],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w499 : Wins g499 := branching (S:=[g450,g467,g495,g454,g455,g498]) (c:=[0,0,0,0,16,265,16,0,0,517,265,784,1040,16,16,16,1289]) (by decide +kernel) (push w450 (push w467 (push w495 (push w454 (push w455 (push w498 emptyBook))))))
def g500 : Family := [[7,10,13]]
theorem w500 : Wins g500 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,10,0,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g501 : Family := [[7,10]]
theorem w501 : Wins g501 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,10,0,0,7,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g502 : Family := [[7,10,13],[6,11,16],[13,14,15,16]]
theorem w502 : Wins g502 := branching (S:=[g500,g481,g501,g484]) (c:=[0,0,0,0,0,0,16,269,0,0,269,16,0,528,269,269,781]) (by decide +kernel) (push w500 (push w481 (push w501 (push w484 emptyBook))))
def g503 : Family := [[4,7,13]]
theorem w503 : Wins g503 := branching (S:=[[]]) (c:=[0,0,0,0,7,0,0,4,0,0,0,0,0,4,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g504 : Family := [[4,7,10,13],[11,16],[13,14,15,16]]
theorem w504 : Wins g504 := branching (S:=[g500,g92,g503,g109,g78,g79]) (c:=[0,0,0,0,16,0,0,272,0,0,528,784,0,1040,784,784,1291]) (by decide +kernel) (push w500 (push w92 (push w503 (push w109 (push w78 (push w79 emptyBook))))))
def g505 : Family := [[4,7,10,13],[6,11,16],[13,14,15,16]]
theorem w505 : Wins g505 := branching (S:=[g481,g109,g78,g79]) (c:=[0,0,0,0,13,0,272,13,0,0,13,272,0,528,272,272,774]) (by decide +kernel) (push w481 (push w109 (push w78 (push w79 emptyBook))))
def g506 : Family := [[4,7,13],[6,11,16],[13,14,15,16]]
theorem w506 : Wins g506 := branching (S:=[g481,g503,g398,g484]) (c:=[0,0,0,0,13,0,272,13,0,0,0,272,0,528,13,13,781]) (by decide +kernel) (push w481 (push w503 (push w398 (push w484 emptyBook))))
def g507 : Family := [[4,7,10,13],[6,16],[13,14,15,16]]
theorem w507 : Wins g507 := branching (S:=[g500,g109,g92,g503,g78,g79]) (c:=[0,0,0,0,16,0,272,528,0,0,784,0,0,1040,272,272,1286]) (by decide +kernel) (push w500 (push w109 (push w92 (push w503 (push w78 (push w79 emptyBook))))))
def g508 : Family := [[6,16],[4,8,16],[13,14,15,16]]
theorem w508 : Wins g508 := branching (S:=[[],g65]) (c:=[0,0,0,0,16,0,16,0,16,0,0,0,0,16,16,16,262]) (by decide +kernel) (push noGoals (push w65 emptyBook))
def g509 : Family := [[10,11],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w509 : Wins g509 := branching (S:=[g452,g20,g508,g65]) (c:=[0,0,0,0,16,0,267,0,16,0,267,522,0,16,16,16,779]) (by decide +kernel) (push w452 (push w20 (push w508 (push w65 emptyBook))))
def g510 : Family := [[4,7,10],[6,11,16],[14,15,16]]
theorem w510 : Wins g510 := branching (S:=[g501,g78,g93,g398,g342]) (c:=[0,0,0,0,16,0,272,528,0,0,784,272,0,0,272,272,1030]) (by decide +kernel) (push w501 (push w78 (push w93 (push w398 (push w342 emptyBook)))))
def g511 : Family := [[4,7,10,13],[6,11,16],[13,15,16]]
theorem w511 : Wins g511 := branching (S:=[g481,g109,g78,g484]) (c:=[0,0,0,0,13,0,272,13,0,0,13,272,0,528,0,272,781]) (by decide +kernel) (push w481 (push w109 (push w78 (push w484 emptyBook))))
def g512 : Family := [[4,7,10,13],[6,11,16],[13,14,16]]
theorem w512 : Wins g512 := branching (S:=[g481,g109,g78,g484]) (c:=[0,0,0,0,13,0,272,13,0,0,13,272,0,528,272,0,781]) (by decide +kernel) (push w481 (push w109 (push w78 (push w484 emptyBook))))
def g513 : Family := [[4,7,10,13],[6,11],[13,14,15]]
theorem w513 : Wins g513 := branching (S:=[g484,g79,g342]) (c:=[0,0,0,0,13,0,267,13,0,0,13,262,0,518,13,13,0]) (by decide +kernel) (push w484 (push w79 (push w342 emptyBook)))
def g514 : Family := [[7,12],[10,11,12],[4,7,10,13],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w514 : Wins g514 := branching (S:=[g502,g504,g486,g505,g506,g507,g509,g510,g511,g512,g513]) (c:=[0,0,0,0,12,0,268,524,780,0,1036,1292,1543,1804,2060,2316,2572]) (by decide +kernel) (push w502 (push w504 (push w486 (push w505 (push w506 (push w507 (push w509 (push w510 (push w511 (push w512 (push w513 emptyBook)))))))))))
def g515 : Family := [[6,16],[13,14,15,16]]
theorem w515 : Wins g515 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,16,0,0,0,0,0,0,16,16,16,262]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g516 : Family := [[11,12],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w516 : Wins g516 := branching (S:=[g1,g18,g19,g515,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,11,0,267,0,523,0,0,780,1035,1291,1547,1803,2059]) (by decide +kernel) (push w1 (push w18 (push w19 (push w515 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g517 : Family := [[5,9],[9,11,12],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w517 : Wins g517 := branching (S:=[g449,g468,g477,g467,g516,g469,g470,g471,g472,g473,g474]) (c:=[0,0,0,0,9,265,528,0,777,1029,0,1289,1545,1801,2057,2313,2569]) (by decide +kernel) (push w449 (push w468 (push w477 (push w467 (push w516 (push w469 (push w470 (push w471 (push w472 (push w473 (push w474 emptyBook)))))))))))
def g518 : Family := [[7,10,13],[6,16],[13,14,15,16]]
theorem w518 : Wins g518 := branching (S:=[g500,g482,g501,g206]) (c:=[0,0,0,0,0,0,16,269,0,0,269,0,0,528,16,16,774]) (by decide +kernel) (push w500 (push w482 (push w501 (push w206 emptyBook))))
def g519 : Family := [[7,8],[4,7,10,13]]
theorem w519 : Wins g519 := branching (S:=[[],g92]) (c:=[0,0,0,0,7,0,0,264,7,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w92 emptyBook))
def g520 : Family := [[6,7,8],[4,7,10,13],[6,16],[13,14,15,16]]
theorem w520 : Wins g520 := branching (S:=[g201,g519,g31,g331,g53,g332,g333,g334,g79]) (c:=[0,0,0,0,6,0,272,518,774,0,1030,0,0,1286,1542,1798,2054]) (by decide +kernel) (push w201 (push w519 (push w31 (push w331 (push w53 (push w332 (push w333 (push w334 (push w79 emptyBook)))))))))
def g521 : Family := [[5,7,8],[5,9],[4,7,10,13]]
theorem w521 : Wins g521 := branching (S:=[g500,g519,g92,g109,g503,g78]) (c:=[0,0,0,0,5,265,0,517,773,773,1029,0,0,1285,0,0,0]) (by decide +kernel) (push w500 (push w519 (push w92 (push w109 (push w503 (push w78 emptyBook))))))
def g522 : Family := [[4,7,13],[6,16],[13,14,15,16]]
theorem w522 : Wins g522 := branching (S:=[g482,g503,g398,g60]) (c:=[0,0,0,0,13,0,272,13,0,0,0,0,0,528,272,272,774]) (by decide +kernel) (push w482 (push w503 (push w398 (push w60 emptyBook))))
def g523 : Family := [[6,8]]
theorem w523 : Wins g523 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g524 : Family := [[6,7,8],[4,7,10]]
theorem w524 : Wins g524 := branching (S:=[[],g523]) (c:=[0,0,0,0,7,0,7,260,7,0,7,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w523 emptyBook))
def g525 : Family := [[5,6,7,8],[5,9],[4,7,10]]
theorem w525 : Wins g525 := branching (S:=[g501,g524,g78,g93,g398]) (c:=[0,0,0,0,5,265,517,773,517,517,1029,0,0,0,0,0,0]) (by decide +kernel) (push w501 (push w524 (push w78 (push w93 (push w398 emptyBook)))))
def g526 : Family := [[6,7,8],[4,7,10,13]]
theorem w526 : Wins g526 := branching (S:=[[],g92]) (c:=[0,0,0,0,7,0,7,262,7,0,7,0,0,7,0,0,0]) (by decide +kernel) (push noGoals (push w92 emptyBook))
def g527 : Family := [[5,6,7,8],[5,9],[4,7,10,13]]
theorem w527 : Wins g527 := branching (S:=[g500,g526,g109,g92,g503,g78]) (c:=[0,0,0,0,5,265,517,773,517,517,1029,0,0,1285,0,0,0]) (by decide +kernel) (push w500 (push w526 (push w109 (push w92 (push w503 (push w78 emptyBook))))))
def g528 : Family := [[5,9]]
theorem w528 : Wins g528 := branching (S:=[[]]) (c:=[0,0,0,0,0,9,0,0,0,5,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g529 : Family := [[5,9],[4,7,10,13],[13,14,15]]
theorem w529 : Wins g529 := branching (S:=[g528,g79,g342]) (c:=[0,0,0,0,13,265,0,13,0,261,13,0,0,517,13,13,0]) (by decide +kernel) (push w528 (push w79 (push w342 emptyBook)))
def g530 : Family := [[5,6,7,8],[5,9],[4,7,10,13],[6,16],[13,14,15,16]]
theorem w530 : Wins g530 := branching (S:=[g518,g520,g521,g488,g507,g522,g525,g527,g529]) (c:=[0,0,0,0,5,265,528,773,1029,1029,1285,0,0,1552,1808,1808,2054]) (by decide +kernel) (push w518 (push w520 (push w521 (push w488 (push w507 (push w522 (push w525 (push w527 (push w529 emptyBook)))))))))
def g531 : Family := [[6,11],[4,8],[13,14,15]]
theorem w531 : Wins g531 := branching (S:=[g456,g65,g489,g496,g497]) (c:=[0,0,0,0,8,0,267,0,4,0,0,262,0,516,772,1028,0]) (by decide +kernel) (push w456 (push w65 (push w489 (push w496 (push w497 emptyBook)))))
def g532 : Family := [[5,9],[9,10,11],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w532 : Wins g532 := branching (S:=[g455,g470,g509,g508,g531]) (c:=[0,0,0,0,16,265,16,0,16,517,265,777,0,16,16,16,1033]) (by decide +kernel) (push w455 (push w470 (push w509 (push w508 (push w531 emptyBook)))))
def g533 : Family := [[10,11,12],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w533 : Wins g533 := branching (S:=[g143,g23,g451,g452,g69]) (c:=[0,0,0,0,16,0,16,0,16,0,267,528,784,0,16,16,1035]) (by decide +kernel) (push w143 (push w23 (push w451 (push w452 (push w69 emptyBook)))))
def g534 : Family := [[6,11],[4,8,12]]
theorem w534 : Wins g534 := branching (S:=[g457,g22,g484]) (c:=[0,0,0,0,6,0,267,0,516,0,0,262,516,0,0,0,0]) (by decide +kernel) (push w457 (push w22 (push w484 emptyBook)))
def g535 : Family := [[6,11],[4,8,12],[14,15]]
theorem w535 : Wins g535 := branching (S:=[g458,g69,g489,g534]) (c:=[0,0,0,0,6,0,267,0,516,0,0,262,516,0,783,782,0]) (by decide +kernel) (push w458 (push w69 (push w489 (push w534 emptyBook))))
def g536 : Family := [[5,9],[9,10,11,12],[6,11,16],[4,8,12,16],[14,15,16]]
theorem w536 : Wins g536 := branching (S:=[g450,g471,g533,g454,g455,g535]) (c:=[0,0,0,0,16,265,16,0,16,517,265,784,1040,0,16,16,1289]) (by decide +kernel) (push w450 (push w471 (push w533 (push w454 (push w455 (push w535 emptyBook))))))
def g537 : Family := [[10,11,12],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w537 : Wins g537 := branching (S:=[g143,g24,g451,g452,g73]) (c:=[0,0,0,0,16,0,16,0,16,0,267,528,784,16,0,16,1035]) (by decide +kernel) (push w143 (push w24 (push w451 (push w452 (push w73 emptyBook)))))
def g538 : Family := [[6,11],[4,8,12],[13,15]]
theorem w538 : Wins g538 := branching (S:=[g459,g73,g496,g534]) (c:=[0,0,0,0,6,0,267,0,516,0,0,262,516,783,0,781,0]) (by decide +kernel) (push w459 (push w73 (push w496 (push w534 emptyBook))))
def g539 : Family := [[5,9],[9,10,11,12],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w539 : Wins g539 := branching (S:=[g450,g472,g537,g454,g455,g538]) (c:=[0,0,0,0,16,265,16,0,16,517,265,784,1040,16,0,16,1289]) (by decide +kernel) (push w450 (push w472 (push w537 (push w454 (push w455 (push w538 emptyBook))))))
def g540 : Family := [[10,11,12],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w540 : Wins g540 := branching (S:=[g143,g25,g451,g452,g76]) (c:=[0,0,0,0,16,0,16,0,16,0,267,528,784,16,16,0,1035]) (by decide +kernel) (push w143 (push w25 (push w451 (push w452 (push w76 emptyBook)))))
def g541 : Family := [[6,11],[4,8,12],[13,14]]
theorem w541 : Wins g541 := branching (S:=[g460,g76,g497,g534]) (c:=[0,0,0,0,6,0,267,0,516,0,0,262,516,782,781,0,0]) (by decide +kernel) (push w460 (push w76 (push w497 (push w534 emptyBook))))
def g542 : Family := [[5,9],[9,10,11,12],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w542 : Wins g542 := branching (S:=[g450,g473,g540,g454,g455,g541]) (c:=[0,0,0,0,16,265,16,0,16,517,265,784,1040,16,16,0,1289]) (by decide +kernel) (push w450 (push w473 (push w540 (push w454 (push w455 (push w541 emptyBook))))))
def g543 : Family := [[7,10],[14,15]]
theorem w543 : Wins g543 := branching (S:=[g10,g501]) (c:=[0,0,0,0,0,0,0,10,0,0,7,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w501 emptyBook))
def g544 : Family := [[7,10,13],[6,11],[13,14,15]]
theorem w544 : Wins g544 := branching (S:=[g206,g484,g543]) (c:=[0,0,0,0,0,0,11,269,0,0,269,6,0,518,269,269,0]) (by decide +kernel) (push w206 (push w484 (push w543 emptyBook)))
def g545 : Family := [[7,8],[4,7,10,13],[13,14,15]]
theorem w545 : Wins g545 := branching (S:=[g0,g39,g10,g12,g14]) (c:=[0,0,0,0,7,0,0,264,7,0,7,0,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w39 (push w10 (push w12 (push w14 emptyBook)))))
def g546 : Family := [[6,7,8],[4,7,10,13],[6,11],[13,14,15]]
theorem w546 : Wins g546 := branching (S:=[g206,g545,g39,g79,g60,g342,g85,g86]) (c:=[0,0,0,0,6,0,267,518,774,0,1030,774,0,1286,1542,1798,0]) (by decide +kernel) (push w206 (push w545 (push w39 (push w79 (push w60 (push w342 (push w85 (push w86 emptyBook))))))))
def g547 : Family := [[5,7,8],[5,9],[4,7,10,13],[13,14,15]]
theorem w547 : Wins g547 := branching (S:=[g206,g545,g39,g79,g60,g342,g85,g86]) (c:=[0,0,0,0,5,265,0,517,773,773,1029,0,0,1285,1541,1797,0]) (by decide +kernel) (push w206 (push w545 (push w39 (push w79 (push w60 (push w342 (push w85 (push w86 emptyBook))))))))
def g548 : Family := [[4,7,13],[6,11],[13,14,15]]
theorem w548 : Wins g548 := branching (S:=[g484,g60,g489]) (c:=[0,0,0,0,13,0,267,13,0,0,0,262,0,516,13,13,0]) (by decide +kernel) (push w484 (push w60 (push w489 emptyBook)))
def g549 : Family := [[4,7,10],[6,11]]
theorem w549 : Wins g549 := branching (S:=[g501,g78,g484]) (c:=[0,0,0,0,6,0,267,516,0,0,516,262,0,0,0,0,0]) (by decide +kernel) (push w501 (push w78 (push w484 emptyBook)))
def g550 : Family := [[4,7,10],[6,11],[14,15]]
theorem w550 : Wins g550 := branching (S:=[g543,g342,g489,g549]) (c:=[0,0,0,0,6,0,267,516,0,0,516,262,0,0,783,782,0]) (by decide +kernel) (push w543 (push w342 (push w489 (push w549 emptyBook))))
def g551 : Family := [[4,7,10,13],[6,11],[13,15]]
theorem w551 : Wins g551 := branching (S:=[g484,g85,g549]) (c:=[0,0,0,0,13,0,267,13,0,0,13,262,0,527,0,13,0]) (by decide +kernel) (push w484 (push w85 (push w549 emptyBook)))
def g552 : Family := [[4,7,10,13],[6,11],[13,14]]
theorem w552 : Wins g552 := branching (S:=[g484,g86,g549]) (c:=[0,0,0,0,13,0,267,13,0,0,13,262,0,526,13,0,0]) (by decide +kernel) (push w484 (push w86 (push w549 emptyBook)))
def g553 : Family := [[5,6,7,8],[5,9],[4,7,10,13],[6,11],[13,14,15]]
theorem w553 : Wins g553 := branching (S:=[g544,g546,g547,g493,g513,g548,g529,g550,g551,g552]) (c:=[0,0,0,0,5,265,523,773,1029,1029,1285,1542,0,1797,2053,2309,0]) (by decide +kernel) (push w544 (push w546 (push w547 (push w493 (push w513 (push w548 (push w529 (push w550 (push w551 (push w552 emptyBook))))))))))
def g554 : Family := [[5,6,7,8],[5,9],[7,12],[9,10,11,12],[4,7,10,13],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w554 : Wins g554 := branching (S:=[g462,g475,g480,g494,g499,g514,g517,g530,g532,g536,g539,g542,g553]) (c:=[0,0,0,0,7,265,519,780,1031,1285,1543,1804,2055,2311,2567,2823,3084]) (by decide +kernel) (push w462 (push w475 (push w480 (push w494 (push w499 (push w514 (push w517 (push w530 (push w532 (push w536 (push w539 (push w542 (push w553 emptyBook)))))))))))))
def g555 : Family := [[6,11,16],[13,14,15,16]]
theorem w555 : Wins g555 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,16,16,16,262]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g556 : Family := [[11,16],[13,14,15,16]]
theorem w556 : Wins g556 := branching (S:=[[],g0]) (c:=[0,0,0,0,0,0,0,0,0,0,0,16,0,16,16,16,267]) (by decide +kernel) (push noGoals (push w0 emptyBook))
def g557 : Family := [[5,6,8],[6,16]]
theorem w557 : Wins g557 := branching (S:=[[],g262]) (c:=[0,0,0,0,0,6,272,0,6,0,0,0,0,0,0,0,6]) (by decide +kernel) (push noGoals (push w262 emptyBook))
def g558 : Family := [[5,6,8],[11,15],[6,11,16],[13,14,15,16]]
theorem w558 : Wins g558 := branching (S:=[g106,g28,g557,g34,g197,g198,g199]) (c:=[0,0,0,0,0,6,267,0,6,0,0,527,0,779,1035,1291,1547]) (by decide +kernel) (push w106 (push w28 (push w557 (push w34 (push w197 (push w198 (push w199 emptyBook)))))))
def g559 : Family := [[6,11,16],[13,15,16]]
theorem w559 : Wins g559 := branching (S:=[[],g12]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,16,0,16,262]) (by decide +kernel) (push noGoals (push w12 emptyBook))
def g560 : Family := [[6,11,16],[13,14,16]]
theorem w560 : Wins g560 := branching (S:=[[],g14]) (c:=[0,0,0,0,0,0,16,0,0,0,0,16,0,16,16,0,262]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g561 : Family := [[5,6,7,8],[7,12],[7,11,15],[6,11,16],[13,14,15,16]]
theorem w561 : Wins g561 := branching (S:=[g555,g556,g558,g515,g483,g559,g560,g456]) (c:=[0,0,0,0,0,7,263,524,7,0,0,775,7,1031,1287,1543,1799]) (by decide +kernel) (push w555 (push w556 (push w558 (push w515 (push w483 (push w559 (push w560 (push w456 emptyBook))))))))
def g562 : Family := [[10,13],[11,15]]
theorem w562 : Wins g562 := branching (S:=[g91,g117]) (c:=[0,0,0,0,0,0,0,0,0,0,13,271,0,10,0,267,0]) (by decide +kernel) (push w91 (push w117 emptyBook))
def g563 : Family := [[5,7,8],[7,10,13],[7,11,15]]
theorem w563 : Wins g563 := branching (S:=[[],g562]) (c:=[0,0,0,0,0,7,0,261,7,0,7,7,0,7,0,7,0]) (by decide +kernel) (push noGoals (push w562 emptyBook))
def g564 : Family := [[12,16]]
theorem w564 : Wins g564 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,12]) (by decide +kernel) (push noGoals emptyBook)
def g565 : Family := [[5,6],[12,16]]
theorem w565 : Wins g565 := branching (S:=[g564,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,272,0,0,0,268]) (by decide +kernel) (push w564 (push w195 emptyBook))
def g566 : Family := [[5,6,8],[8,12,16]]
theorem w566 : Wins g566 := branching (S:=[[],g564]) (c:=[0,0,0,0,0,8,8,0,261,0,0,0,8,0,0,0,8]) (by decide +kernel) (push noGoals (push w564 emptyBook))
def g567 : Family := [[5,6,8],[8,12,16],[14,15,16]]
theorem w567 : Wins g567 := branching (S:=[g5,g195,g33,g10]) (c:=[0,0,0,0,0,8,8,0,272,0,0,0,8,0,528,528,776]) (by decide +kernel) (push w5 (push w195 (push w33 (push w10 emptyBook))))
def g568 : Family := [[10,13],[13,14,15]]
theorem w568 : Wins g568 := branching (S:=[[],g10]) (c:=[0,0,0,0,0,0,0,0,0,0,13,0,0,266,13,13,0]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g569 : Family := [[5,6,8],[10,13],[8,12,16],[13,14,15,16]]
theorem w569 : Wins g569 := branching (S:=[g202,g565,g566,g567,g568]) (c:=[0,0,0,0,0,8,8,0,269,0,525,0,8,778,525,525,1032]) (by decide +kernel) (push w202 (push w565 (push w566 (push w567 (push w568 emptyBook)))))
def g570 : Family := [[5,6,7],[7,10,13],[7,11,15]]
theorem w570 : Wins g570 := branching (S:=[[],g562]) (c:=[0,0,0,0,0,7,7,261,0,0,7,7,0,7,0,7,0]) (by decide +kernel) (push noGoals (push w562 emptyBook))
def g571 : Family := [[6,16],[8,12,16],[13,14,15,16]]
theorem w571 : Wins g571 := branching (S:=[[],g16]) (c:=[0,0,0,0,0,0,16,0,16,0,0,0,16,16,16,16,262]) (by decide +kernel) (push noGoals (push w16 emptyBook))
def g572 : Family := [[5,6,8],[11,15]]
theorem w572 : Wins g572 := branching (S:=[g91,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w33 emptyBook))
def g573 : Family := [[5,6,7,8],[7,10,13],[7,11,15]]
theorem w573 : Wins g573 := branching (S:=[[],g572]) (c:=[0,0,0,0,0,7,7,266,7,0,7,7,0,7,0,7,0]) (by decide +kernel) (push noGoals (push w572 emptyBook))
def g574 : Family := [[6,11,16],[8,12,16],[14,15,16]]
theorem w574 : Wins g574 := branching (S:=[[],g458]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,16,0,16,16,262]) (by decide +kernel) (push noGoals (push w458 emptyBook))
def g575 : Family := [[6,11,16],[8,12,16],[13,14,16]]
theorem w575 : Wins g575 := branching (S:=[[],g460]) (c:=[0,0,0,0,0,0,16,0,16,0,0,16,16,16,16,0,262]) (by decide +kernel) (push noGoals (push w460 emptyBook))
def g576 : Family := [[5,6,7],[7,10,13],[13,14,15]]
theorem w576 : Wins g576 := branching (S:=[g0,g195,g10,g83]) (c:=[0,0,0,0,0,7,7,269,0,0,7,0,0,519,781,781,0]) (by decide +kernel) (push w0 (push w195 (push w10 (push w83 emptyBook))))
def g577 : Family := [[5,6,7,8],[8,12]]
theorem w577 : Wins g577 := branching (S:=[[],g83]) (c:=[0,0,0,0,0,8,8,8,268,0,0,0,8,0,0,0,0]) (by decide +kernel) (push noGoals (push w83 emptyBook))
def g578 : Family := [[5,6,7,8],[7,10,13],[8,12],[13,14,15]]
theorem w578 : Wins g578 := branching (S:=[g206,g568,g576,g577,g458]) (c:=[0,0,0,0,0,8,8,264,524,0,781,0,8,1031,781,781,0]) (by decide +kernel) (push w206 (push w568 (push w576 (push w577 (push w458 emptyBook)))))
def g579 : Family := [[5,6,7,8],[7,10,13],[7,11,15],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w579 : Wins g579 := branching (S:=[g449,g563,g569,g570,g571,g573,g574,g575,g578]) (c:=[0,0,0,0,0,7,272,523,784,0,7,1031,1296,1543,1296,1799,2059]) (by decide +kernel) (push w449 (push w563 (push w569 (push w570 (push w571 (push w573 (push w574 (push w575 (push w578 emptyBook)))))))))
def g580 : Family := [[2,4]]
theorem w580 : Wins g580 := branching (S:=[[]]) (c:=[0,0,4,0,2,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g581 : Family := [[2,4],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w581 : Wins g581 := branching (S:=[g555,g449,g580,g456]) (c:=[0,0,4,0,258,0,528,0,4,0,0,528,4,528,528,528,772]) (by decide +kernel) (push w555 (push w449 (push w580 (push w456 emptyBook))))
def g582 : Family := [[11,16],[8,12,16],[13,14,15,16]]
theorem w582 : Wins g582 := branching (S:=[[],g16]) (c:=[0,0,0,0,0,0,0,0,16,0,0,16,16,16,16,16,267]) (by decide +kernel) (push noGoals (push w16 emptyBook))
def g583 : Family := [[2,4],[4,8,12],[13,14,15]]
theorem w583 : Wins g583 := branching (S:=[g0,g16,g10,g12,g14]) (c:=[0,0,4,0,258,0,0,0,4,0,0,0,4,516,772,1028,0]) (by decide +kernel) (push w0 (push w16 (push w10 (push w12 (push w14 emptyBook)))))
def g584 : Family := [[2,4],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w584 : Wins g584 := branching (S:=[g556,g582,g580,g583]) (c:=[0,0,4,0,258,0,0,0,528,0,0,528,528,528,528,528,779]) (by decide +kernel) (push w556 (push w582 (push w580 (push w583 emptyBook))))
def g585 : Family := [[8,12,16]]
theorem w585 : Wins g585 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,0,12,0,0,0,8,0,0,0,8]) (by decide +kernel) (push noGoals emptyBook)
def g586 : Family := [[11,15],[8,12,16]]
theorem w586 : Wins g586 := branching (S:=[g564,g585,g91]) (c:=[0,0,0,0,0,0,0,0,11,0,0,271,520,0,0,267,520]) (by decide +kernel) (push w564 (push w585 (push w91 emptyBook)))
def g587 : Family := [[4,10,13],[4,12,16]]
theorem w587 : Wins g587 := branching (S:=[g564,[]]) (c:=[0,0,0,0,10,0,0,0,0,0,260,0,260,260,0,0,260]) (by decide +kernel) (push w564 (push noGoals emptyBook))
def g588 : Family := [[4,10,13],[4,8,12,16]]
theorem w588 : Wins g588 := branching (S:=[g585,[]]) (c:=[0,0,0,0,10,0,0,0,260,0,260,0,260,260,0,0,260]) (by decide +kernel) (push w585 (push noGoals emptyBook))
def g589 : Family := [[4,10,13],[4,8,16]]
theorem w589 : Wins g589 := branching (S:=[g117,[]]) (c:=[0,0,0,0,8,0,0,0,260,0,260,0,0,260,0,0,260]) (by decide +kernel) (push w117 (push noGoals emptyBook))
def g590 : Family := [[4,10],[4,8,12,16]]
theorem w590 : Wins g590 := branching (S:=[g585,[]]) (c:=[0,0,0,0,10,0,0,0,260,0,260,0,260,0,0,0,260]) (by decide +kernel) (push w585 (push noGoals emptyBook))
def g591 : Family := [[4,8,12,16]]
theorem w591 : Wins g591 := branching (S:=[[]]) (c:=[0,0,0,0,8,0,0,0,4,0,0,0,4,0,0,0,4]) (by decide +kernel) (push noGoals emptyBook)
def g592 : Family := [[4,10,13],[4,8,12,16],[13,14,16]]
theorem w592 : Wins g592 := branching (S:=[g585,g7,g591,g37,g22]) (c:=[0,0,0,0,13,0,0,0,260,0,525,0,260,772,525,0,1037]) (by decide +kernel) (push w585 (push w7 (push w591 (push w37 (push w22 emptyBook)))))
def g593 : Family := [[4,10,13],[4,8,12]]
theorem w593 : Wins g593 := branching (S:=[g117,[]]) (c:=[0,0,0,0,8,0,0,0,260,0,260,0,260,260,0,0,0]) (by decide +kernel) (push w117 (push noGoals emptyBook))
def g594 : Family := [[4,10,13],[11,15],[4,8,12,16],[13,14,15,16]]
theorem w594 : Wins g594 := branching (S:=[g586,g587,g106,g588,g589,g590,g592,g593]) (c:=[0,0,0,0,13,0,0,0,271,0,516,783,1039,1295,783,1547,1807]) (by decide +kernel) (push w586 (push w587 (push w106 (push w588 (push w589 (push w590 (push w592 (push w593 emptyBook))))))))
def g595 : Family := [[4,10,13],[4,12,16],[13,14,15,16]]
theorem w595 : Wins g595 := branching (S:=[g564,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,13,0,0,0,0,0,260,0,260,516,772,1028,1284]) (by decide +kernel) (push w564 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g596 : Family := [[5,8],[14,15,16]]
theorem w596 : Wins g596 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,0,261,517,773]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g597 : Family := [[5,8],[4,10,13],[4,8,12,16],[13,14,15,16]]
theorem w597 : Wins g597 := branching (S:=[g202,g31,g595,g28,g596,g36,g38,g39]) (c:=[0,0,0,0,8,264,0,0,517,0,772,0,264,1028,1288,1544,1800]) (by decide +kernel) (push w202 (push w31 (push w595 (push w28 (push w596 (push w36 (push w38 (push w39 emptyBook))))))))
def g598 : Family := [[11,15],[12,16]]
theorem w598 : Wins g598 := branching (S:=[g564,g91]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,272,0,0,11,268]) (by decide +kernel) (push w564 (push w91 emptyBook))
def g599 : Family := [[4,12,16]]
theorem w599 : Wins g599 := branching (S:=[[]]) (c:=[0,0,0,0,12,0,0,0,0,0,0,0,4,0,0,0,4]) (by decide +kernel) (push noGoals emptyBook)
end StripBook.Higher.Jagged.Sharp
