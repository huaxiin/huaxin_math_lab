import X06
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g1400 : Family := [[6,10],[9,10,11,12]]
theorem w1400 : Wins g1400 := branching (S:=[[],g56]) (c:=[0,0,0,0,0,0,10,0,0,10,262,10,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g1401 : Family := [[6,9],[9,10,11,12]]
theorem w1401 : Wins g1401 := branching (S:=[[],g143]) (c:=[0,0,0,0,0,0,9,0,0,262,9,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w143 emptyBook))
def g1402 : Family := [[3,9],[9,10,11,12]]
theorem w1402 : Wins g1402 := branching (S:=[[],g143]) (c:=[0,0,0,9,0,0,0,0,0,259,9,9,9,0,0,0,0]) (by decide +kernel) (push noGoals (push w143 emptyBook))
def g1403 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12]]
theorem w1403 : Wins g1403 := branching (S:=[g1400,g1401,g1402,g1250,g1358,g1373,g1385,g1249]) (c:=[3,0,0,256,0,0,512,0,768,1027,1280,1536,1792,0,0,0,0]) (by decide +kernel) (push w1400 (push w1401 (push w1402 (push w1250 (push w1358 (push w1373 (push w1385 (push w1249 emptyBook))))))))
def g1404 : Family := [[3,6],[14,15]]
theorem w1404 : Wins g1404 := branching (S:=[g10,g1286]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1286 emptyBook))
def g1405 : Family := [[3,6,9],[9,10,11,12],[4,8,12],[14,15]]
theorem w1405 : Wins g1405 := branching (S:=[g69,g1264,g1404,g413,g1287]) (c:=[0,0,0,9,268,0,9,0,268,524,9,9,777,0,1039,1038,0]) (by decide +kernel) (push w69 (push w1264 (push w1404 (push w413 (push w1287 emptyBook)))))
def g1406 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[4,8,12,16],[14,15,16]]
theorem w1406 : Wins g1406 := branching (S:=[g70,g1398,g1265,g1399,g1338,g1359,g1374,g1386,g1393,g1403,g1405]) (c:=[3,0,0,256,512,0,768,0,1024,1283,1536,1792,2048,0,2320,2320,2560]) (by decide +kernel) (push w70 (push w1398 (push w1265 (push w1399 (push w1338 (push w1359 (push w1374 (push w1386 (push w1393 (push w1403 (push w1405 emptyBook)))))))))))
def g1407 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1407 : Wins g1407 := branching (S:=[g13,g24,g44,g1289,g63,g67,g72,g73]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,1289,0,1545,1801]) (by decide +kernel) (push w13 (push w24 (push w44 (push w1289 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g1408 : Family := [[3,9],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1408 : Wins g1408 := branching (S:=[g24,g13,g44,g1289,g63,g67,g72,g73]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,1033,1289,0,1545,1801]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1289 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g1409 : Family := [[3,6],[13,15]]
theorem w1409 : Wins g1409 := branching (S:=[g12,g1286]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1286 emptyBook))
def g1410 : Family := [[3,6,9],[9,10,11,12],[4,8,12],[13,15]]
theorem w1410 : Wins g1410 := branching (S:=[g73,g1267,g1409,g415,g1287]) (c:=[0,0,0,9,268,0,9,0,268,524,9,9,777,1039,0,1037,0]) (by decide +kernel) (push w73 (push w1267 (push w1409 (push w415 (push w1287 emptyBook)))))
def g1411 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[4,8,12,16],[13,15,16]]
theorem w1411 : Wins g1411 := branching (S:=[g74,g1407,g1268,g1408,g1339,g1361,g1375,g1387,g1394,g1403,g1410]) (c:=[3,0,0,256,512,0,768,0,1024,1283,1536,1792,2048,2320,0,2320,2560]) (by decide +kernel) (push w74 (push w1407 (push w1268 (push w1408 (push w1339 (push w1361 (push w1375 (push w1387 (push w1394 (push w1403 (push w1410 emptyBook)))))))))))
def g1412 : Family := [[6,9],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1412 : Wins g1412 := branching (S:=[g15,g25,g45,g1291,g64,g68,g72,g76]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,1289,1545,0,1801]) (by decide +kernel) (push w15 (push w25 (push w45 (push w1291 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g1413 : Family := [[3,9],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1413 : Wins g1413 := branching (S:=[g25,g15,g45,g1291,g64,g68,g72,g76]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,1033,1289,1545,0,1801]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1291 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g1414 : Family := [[3,6],[13,14]]
theorem w1414 : Wins g1414 := branching (S:=[g14,g1286]) (c:=[0,0,0,6,0,0,3,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1286 emptyBook))
def g1415 : Family := [[3,6,9],[9,10,11,12],[4,8,12],[13,14]]
theorem w1415 : Wins g1415 := branching (S:=[g76,g1270,g1414,g417,g1287]) (c:=[0,0,0,9,268,0,9,0,268,524,9,9,777,1038,1037,0,0]) (by decide +kernel) (push w76 (push w1270 (push w1414 (push w417 (push w1287 emptyBook)))))
def g1416 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[4,8,12,16],[13,14,16]]
theorem w1416 : Wins g1416 := branching (S:=[g77,g1412,g1271,g1413,g1340,g1363,g1376,g1388,g1395,g1403,g1415]) (c:=[3,0,0,256,512,0,768,0,1024,1283,1536,1792,2048,2320,2320,0,2560]) (by decide +kernel) (push w77 (push w1412 (push w1271 (push w1413 (push w1340 (push w1363 (push w1376 (push w1388 (push w1395 (push w1403 (push w1415 emptyBook)))))))))))
def g1417 : Family := [[6,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1417 : Wins g1417 := branching (S:=[g16,g26,g46,g1304,g65,g69,g73,g76]) (c:=[0,0,0,0,10,0,266,0,522,266,774,266,1034,1290,1546,1802,0]) (by decide +kernel) (push w16 (push w26 (push w46 (push w1304 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g1418 : Family := [[10,11,12],[4,8,12],[13,14,15]]
theorem w1418 : Wins g1418 := branching (S:=[g0,g419,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,12,0,12,12,260,524,780,1036,0]) (by decide +kernel) (push w0 (push w419 (push w10 (push w12 (push w14 emptyBook)))))
def g1419 : Family := [[6,9],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1419 : Wins g1419 := branching (S:=[g16,g26,g46,g1418,g65,g69,g73,g76]) (c:=[0,0,0,0,9,0,265,0,521,774,265,265,1033,1289,1545,1801,0]) (by decide +kernel) (push w16 (push w26 (push w46 (push w1418 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g1420 : Family := [[3,9],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1420 : Wins g1420 := branching (S:=[g26,g16,g46,g1418,g65,g69,g73,g76]) (c:=[0,0,0,9,265,0,0,0,521,771,9,9,1033,1289,1545,1801,0]) (by decide +kernel) (push w26 (push w16 (push w46 (push w1418 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g1421 : Family := [[0,3,8],[3,6,9],[0,6,10],[9,10,11,12],[4,8,12],[13,14,15]]
theorem w1421 : Wins g1421 := branching (S:=[g1417,g1419,g1273,g1420,g1341,g1365,g1377,g1389,g1396,g1405,g1410,g1415]) (c:=[3,0,0,256,520,0,768,0,1024,1283,1536,1792,2056,2304,2560,2816,0]) (by decide +kernel) (push w1417 (push w1419 (push w1273 (push w1420 (push w1341 (push w1365 (push w1377 (push w1389 (push w1396 (push w1405 (push w1410 (push w1415 emptyBook))))))))))))
def g1422 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,6,10],[7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1422 : Wins g1422 := branching (S:=[g88,g1243,g1274,g1295,g1313,g1329,g1342,g1366,g1378,g1390,g1397,g1406,g1411,g1416,g1421]) (c:=[3,0,0,262,519,775,1027,1292,1543,1799,2055,2311,2567,2823,3079,3335,3591]) (by decide +kernel) (push w88 (push w1243 (push w1274 (push w1295 (push w1313 (push w1329 (push w1342 (push w1366 (push w1378 (push w1390 (push w1397 (push w1406 (push w1411 (push w1416 (push w1421 emptyBook)))))))))))))))
def g1423 : Family := [[0,2,10],[13,14,15,16]]
theorem w1423 : Wins g1423 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1424 : Family := [[0,2,10]]
theorem w1424 : Wins g1424 := branching (S:=[[]]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1425 : Family := [[0,2,10],[13,14,15]]
theorem w1425 : Wins g1425 := branching (S:=[g0,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1424 emptyBook))
def g1426 : Family := [[0,8],[0,2,10],[8,12,16],[13,14,15,16]]
theorem w1426 : Wins g1426 := branching (S:=[g104,g1,g2,g1423,g11,g13,g15,g1425]) (c:=[8,0,256,0,0,0,0,0,512,0,256,0,776,1024,1280,1536,1800]) (by decide +kernel) (push w104 (push w1 (push w2 (push w1423 (push w11 (push w13 (push w15 (push w1425 emptyBook))))))))
def g1427 : Family := [[10,11,12],[12,16],[13,14,15,16]]
theorem w1427 : Wins g1427 := branching (S:=[g3,g452,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,0,0,12,12,272,524,780,1036,1292]) (by decide +kernel) (push w3 (push w452 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1428 : Family := [[6,9],[9,10,11]]
theorem w1428 : Wins g1428 := branching (S:=[[],g452]) (c:=[0,0,0,0,0,0,9,0,0,262,9,9,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w452 emptyBook))
def g1429 : Family := [[6,9],[13,14,15]]
theorem w1429 : Wins g1429 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,9,0,0,6,0,0,0,262,518,774,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1430 : Family := [[6,9],[9,10,11,12],[12,16],[13,14,15,16]]
theorem w1430 : Wins g1430 := branching (S:=[g2,g1427,g1428,g1401,g1429]) (c:=[0,0,0,0,0,0,9,0,0,262,9,9,528,784,784,784,1036]) (by decide +kernel) (push w2 (push w1427 (push w1428 (push w1401 (push w1429 emptyBook)))))
def g1431 : Family := [[0,8],[10,11,12],[8,12,16],[13,14,15,16]]
theorem w1431 : Wins g1431 := branching (S:=[g95,g1427,g140,g141,g142,g144,g145,g146,g147]) (c:=[8,0,0,0,0,0,0,0,256,0,520,776,1032,1288,1544,1800,2056]) (by decide +kernel) (push w95 (push w1427 (push w140 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook)))))))))
def g1432 : Family := [[6,9],[9,11,12],[8,12,16],[13,14,15,16]]
theorem w1432 : Wins g1432 := branching (S:=[g1,g2,g968,g9,g11,g13,g15,g16]) (c:=[0,0,0,0,0,0,9,0,265,518,0,9,777,1033,1289,1545,1801]) (by decide +kernel) (push w1 (push w2 (push w968 (push w9 (push w11 (push w13 (push w15 (push w16 emptyBook))))))))
def g1433 : Family := [[0,2,6],[13,14,15,16]]
theorem w1433 : Wins g1433 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,1024]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g1434 : Family := [[0,2,6,10]]
theorem w1434 : Wins g1434 := branching (S:=[[]]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1435 : Family := [[0,2,6,10],[13,14,15,16]]
theorem w1435 : Wins g1435 := branching (S:=[g3,g1434]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,269]) (by decide +kernel) (push w3 (push w1434 emptyBook))
def g1436 : Family := [[0,2,6,10],[14,15,16]]
theorem w1436 : Wins g1436 := branching (S:=[g5,g1434]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w1434 emptyBook))
def g1437 : Family := [[0,2,6,10],[13,15,16]]
theorem w1437 : Wins g1437 := branching (S:=[g6,g1434]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w1434 emptyBook))
def g1438 : Family := [[0,2,6,10],[13,14,16]]
theorem w1438 : Wins g1438 := branching (S:=[g7,g1434]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w1434 emptyBook))
def g1439 : Family := [[0,2,6,10],[13,14,15]]
theorem w1439 : Wins g1439 := branching (S:=[g0,g1434]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,269,0]) (by decide +kernel) (push w0 (push w1434 emptyBook))
def g1440 : Family := [[6,9],[0,2,6,10],[9,10,12],[13,14,15,16]]
theorem w1440 : Wins g1440 := branching (S:=[g97,g1423,g141,g1433,g1435,g1436,g1437,g1438,g1439]) (c:=[6,0,6,0,0,0,265,0,0,518,777,0,1033,1289,1545,1801,2057]) (by decide +kernel) (push w97 (push w1423 (push w141 (push w1433 (push w1435 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook)))))))))
def g1441 : Family := [[6,9],[0,2,6,10],[9,10,11],[13,14,15,16]]
theorem w1441 : Wins g1441 := branching (S:=[g98,g1423,g142,g1433,g1435,g1436,g1437,g1438,g1439]) (c:=[6,0,6,0,0,0,265,0,0,518,777,1033,0,1289,1545,1801,2057]) (by decide +kernel) (push w98 (push w1423 (push w142 (push w1433 (push w1435 (push w1436 (push w1437 (push w1438 (push w1439 emptyBook)))))))))
def g1442 : Family := [[0,2,10],[14,15,16]]
theorem w1442 : Wins g1442 := branching (S:=[g5,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,270]) (by decide +kernel) (push w5 (push w1424 emptyBook))
def g1443 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[14,15,16]]
theorem w1443 : Wins g1443 := branching (S:=[g99,g1442,g144,g153,g1436,g171,g172,g173]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,0,1286,1542,1798]) (by decide +kernel) (push w99 (push w1442 (push w144 (push w153 (push w1436 (push w171 (push w172 (push w173 emptyBook))))))))
def g1444 : Family := [[0,2,10],[13,15,16]]
theorem w1444 : Wins g1444 := branching (S:=[g6,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,269]) (by decide +kernel) (push w6 (push w1424 emptyBook))
def g1445 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,15,16]]
theorem w1445 : Wins g1445 := branching (S:=[g100,g1444,g145,g154,g1437,g171,g177,g1238]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1286,0,1542,1798]) (by decide +kernel) (push w100 (push w1444 (push w145 (push w154 (push w1437 (push w171 (push w177 (push w1238 emptyBook))))))))
def g1446 : Family := [[0,2,10],[13,14,16]]
theorem w1446 : Wins g1446 := branching (S:=[g7,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,269]) (by decide +kernel) (push w7 (push w1424 emptyBook))
def g1447 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,14,16]]
theorem w1447 : Wins g1447 := branching (S:=[g101,g1446,g146,g155,g1438,g172,g177,g180]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1286,1542,0,1798]) (by decide +kernel) (push w101 (push w1446 (push w146 (push w155 (push w1438 (push w172 (push w177 (push w180 emptyBook))))))))
def g1448 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,14,15]]
theorem w1448 : Wins g1448 := branching (S:=[g102,g1425,g147,g156,g1439,g173,g1238,g180]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1286,1542,1798,0]) (by decide +kernel) (push w102 (push w1425 (push w147 (push w156 (push w1439 (push w173 (push w1238 (push w180 emptyBook))))))))
def g1449 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11,12],[8,12,16],[13,14,15,16]]
theorem w1449 : Wins g1449 := branching (S:=[g105,g1245,g1426,g1430,g1431,g1432,g1440,g1441,g1443,g1445,g1447,g1448]) (c:=[8,0,256,0,0,0,521,0,768,1030,1280,1544,1800,2056,2312,2568,2824]) (by decide +kernel) (push w105 (push w1245 (push w1426 (push w1430 (push w1431 (push w1432 (push w1440 (push w1441 (push w1443 (push w1445 (push w1447 (push w1448 emptyBook))))))))))))
def g1450 : Family := [[6,9],[0,2,6,10],[9,10,11,12],[13,14,15,16]]
theorem w1450 : Wins g1450 := branching (S:=[g90,g1423,g95,g96,g1435,g99,g100,g101,g102]) (c:=[6,0,6,0,0,0,265,0,0,518,774,1033,1033,1286,1542,1798,2054]) (by decide +kernel) (push w90 (push w1423 (push w95 (push w96 (push w1435 (push w99 (push w100 (push w101 (push w102 emptyBook)))))))))
def g1451 : Family := [[0,8],[0,2,10],[4,8,12,16],[13,14,15,16]]
theorem w1451 : Wins g1451 := branching (S:=[g104,g18,g1,g19,g20,g23,g24,g25,g26]) (c:=[8,0,256,0,512,0,0,0,768,0,256,0,1024,1280,1536,1792,2048]) (by decide +kernel) (push w104 (push w18 (push w1 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1452 : Family := [[0,8],[0,2,6,10],[4,8,12,16],[13,14,15,16]]
theorem w1452 : Wins g1452 := branching (S:=[g158,g18,g1435,g19,g23,g24,g25,g1439]) (c:=[8,0,256,0,520,0,256,0,768,0,256,0,520,1024,1280,1536,1800]) (by decide +kernel) (push w158 (push w18 (push w1435 (push w19 (push w23 (push w24 (push w25 (push w1439 emptyBook))))))))
def g1453 : Family := [[0,8],[6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,14,15,16]]
theorem w1453 : Wins g1453 := branching (S:=[g105,g1276,g1450,g1451,g1330,g1233,g1368,g1452,g1441,g1398,g1407,g1412,g1448]) (c:=[8,0,256,0,520,0,777,0,1024,1286,1536,1801,2056,2304,2560,2816,3080]) (by decide +kernel) (push w105 (push w1276 (push w1450 (push w1451 (push w1330 (push w1233 (push w1368 (push w1452 (push w1441 (push w1398 (push w1407 (push w1412 (push w1448 emptyBook)))))))))))))
def g1454 : Family := [[5,8],[4,10,13],[13,14,16]]
theorem w1454 : Wins g1454 := branching (S:=[g262,g38,g914]) (c:=[0,0,0,0,13,264,0,0,261,0,13,0,0,516,13,0,13]) (by decide +kernel) (push w262 (push w38 (push w914 emptyBook)))
def g1455 : Family := [[5,8],[4,10,13],[11,15],[13,14,15,16]]
theorem w1455 : Wins g1455 := branching (S:=[g782,g94,g607,g797,g1454]) (c:=[0,0,0,0,13,264,0,0,261,0,13,527,0,783,527,1035,527]) (by decide +kernel) (push w782 (push w94 (push w607 (push w797 (push w1454 emptyBook)))))
def g1456 : Family := [[5,7,8],[7,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1456 : Wins g1456 := branching (S:=[g1,g18,g1455,g19,g20,g23,g24,g25,g26]) (c:=[0,0,0,0,7,263,0,524,775,0,263,263,1031,1287,1543,1799,2055]) (by decide +kernel) (push w1 (push w18 (push w1455 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1457 : Family := [[0,10],[4,10,13]]
theorem w1457 : Wins g1457 := branching (S:=[[],g121]) (c:=[10,0,0,0,10,0,0,0,0,0,256,0,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1458 : Family := [[11,15],[13,15,16]]
theorem w1458 : Wins g1458 := branching (S:=[[],g112]) (c:=[0,0,0,0,0,0,0,0,0,0,0,15,0,15,0,267,15]) (by decide +kernel) (push noGoals (push w112 emptyBook))
def g1459 : Family := [[0,10],[4,10,13],[13,14,16]]
theorem w1459 : Wins g1459 := branching (S:=[g7,g124,g37,g112,g14]) (c:=[10,0,0,0,10,0,0,0,0,0,256,0,0,522,778,0,1034]) (by decide +kernel) (push w7 (push w124 (push w37 (push w112 (push w14 emptyBook)))))
def g1460 : Family := [[0,10],[4,10,13],[11,15],[13,14,15,16]]
theorem w1460 : Wins g1460 := branching (S:=[g106,g125,g1457,g118,g1458,g1459,g601]) (c:=[10,0,0,0,10,0,0,0,0,0,256,527,0,778,1034,1291,1546]) (by decide +kernel) (push w106 (push w125 (push w1457 (push w118 (push w1458 (push w1459 (push w601 emptyBook)))))))
def g1461 : Family := [[0,2,10],[2,12],[4,10,13]]
theorem w1461 : Wins g1461 := branching (S:=[g92,g1457,g117,g121,g93]) (c:=[2,0,268,0,514,0,0,0,0,0,770,0,2,1026,0,0,0]) (by decide +kernel) (push w92 (push w1457 (push w117 (push w121 (push w93 emptyBook)))))
def g1462 : Family := [[4,10],[11,15],[14,15,16]]
theorem w1462 : Wins g1462 := branching (S:=[g118,g93,g1222]) (c:=[0,0,0,0,10,0,0,0,0,0,4,271,0,0,271,523,271]) (by decide +kernel) (push w118 (push w93 (push w1222 emptyBook)))
def g1463 : Family := [[4,10,13],[13,16]]
theorem w1463 : Wins g1463 := branching (S:=[[],g93]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,272,0,0,13]) (by decide +kernel) (push noGoals (push w93 emptyBook))
def g1464 : Family := [[4,10,13],[11,15],[13,15,16]]
theorem w1464 : Wins g1464 := branching (S:=[g91,g92,g93,g1463]) (c:=[0,0,0,0,13,0,0,0,0,0,13,271,0,527,0,779,271]) (by decide +kernel) (push w91 (push w92 (push w93 (push w1463 emptyBook))))
def g1465 : Family := [[0,2,10],[2,12],[4,10,13],[13,14,16]]
theorem w1465 : Wins g1465 := branching (S:=[g38,g1459,g119,g124,g1222,g1463,g840]) (c:=[2,0,268,0,514,0,0,0,0,0,770,0,2,1026,1282,0,1538]) (by decide +kernel) (push w38 (push w1459 (push w119 (push w124 (push w1222 (push w1463 (push w840 emptyBook)))))))
def g1466 : Family := [[4,10,13],[11,15],[13,14,15]]
theorem w1466 : Wins g1466 := branching (S:=[g91,g92,g93,g840]) (c:=[0,0,0,0,13,0,0,0,0,0,13,271,0,527,271,779,0]) (by decide +kernel) (push w91 (push w92 (push w93 (push w840 emptyBook))))
def g1467 : Family := [[0,2,10],[2,12],[4,10,13],[11,15],[13,14,15,16]]
theorem w1467 : Wins g1467 := branching (S:=[g94,g1460,g120,g125,g1461,g1462,g1464,g1465,g1466]) (c:=[2,0,268,0,514,0,0,0,0,0,770,1039,2,1282,1538,1803,2050]) (by decide +kernel) (push w94 (push w1460 (push w120 (push w125 (push w1461 (push w1462 (push w1464 (push w1465 (push w1466 emptyBook)))))))))
def g1468 : Family := [[4,10,13],[4,16]]
theorem w1468 : Wins g1468 := branching (S:=[g117,[]]) (c:=[0,0,0,0,16,0,0,0,0,0,260,0,0,260,0,0,260]) (by decide +kernel) (push w117 (push noGoals emptyBook))
def g1469 : Family := [[2,12],[4,10,13],[4,12,16]]
theorem w1469 : Wins g1469 := branching (S:=[g92,g117,g137,g1468]) (c:=[0,0,12,0,268,0,0,0,0,0,516,0,770,516,0,0,12]) (by decide +kernel) (push w92 (push w117 (push w137 (push w1468 emptyBook))))
def g1470 : Family := [[4,10,13],[4,16],[13,14,16]]
theorem w1470 : Wins g1470 := branching (S:=[g117,g7,g37,g92,g14]) (c:=[0,0,0,0,16,0,0,0,0,0,260,0,0,516,784,0,1028]) (by decide +kernel) (push w117 (push w7 (push w37 (push w92 (push w14 emptyBook)))))
def g1471 : Family := [[4,10,13],[11,15],[4,16],[13,14,15,16]]
theorem w1471 : Wins g1471 := branching (S:=[g562,g106,g1468,g118,g1458,g1470,g601]) (c:=[0,0,0,0,16,0,0,0,0,0,260,527,0,772,1028,1291,1540]) (by decide +kernel) (push w562 (push w106 (push w1468 (push w118 (push w1458 (push w1470 (push w601 emptyBook)))))))
def g1472 : Family := [[2,12],[11,15],[14,15,16]]
theorem w1472 : Wins g1472 := branching (S:=[g118,g137,g916]) (c:=[0,0,12,0,0,0,0,0,0,0,0,271,2,0,271,523,271]) (by decide +kernel) (push w118 (push w137 (push w916 emptyBook)))
def g1473 : Family := [[2,12],[4,10,13],[4,12,16],[13,14,16]]
theorem w1473 : Wins g1473 := branching (S:=[g38,g119,g288,g1470,g916,g1463,g840]) (c:=[0,0,12,0,268,0,0,0,0,0,516,0,770,1028,1292,0,1548]) (by decide +kernel) (push w38 (push w119 (push w288 (push w1470 (push w916 (push w1463 (push w840 emptyBook)))))))
def g1474 : Family := [[2,12],[4,10,13],[11,15],[4,12,16],[13,14,15,16]]
theorem w1474 : Wins g1474 := branching (S:=[g94,g120,g868,g1469,g1471,g1472,g1464,g1473,g1466]) (c:=[0,0,12,0,268,0,0,0,0,0,516,783,1026,1284,1548,1803,2060]) (by decide +kernel) (push w94 (push w120 (push w868 (push w1469 (push w1471 (push w1472 (push w1464 (push w1473 (push w1466 emptyBook)))))))))
def g1475 : Family := [[5,7],[2,7,12],[4,7,10,13],[7,11,15],[4,12,16],[13,14,15,16]]
theorem w1475 : Wins g1475 := branching (S:=[g19,g2,g1474,g42,g43,g44,g45,g46]) (c:=[0,0,7,0,263,7,0,517,0,0,7,7,775,1031,1287,1543,1799]) (by decide +kernel) (push w19 (push w2 (push w1474 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1476 : Family := [[5,8],[11,15],[13,14,15,16]]
theorem w1476 : Wins g1476 := branching (S:=[g106,g262,g325]) (c:=[0,0,0,0,0,8,0,0,5,0,0,271,0,271,271,523,271]) (by decide +kernel) (push w106 (push w262 (push w325 emptyBook)))
def g1477 : Family := [[5,8],[2,12]]
theorem w1477 : Wins g1477 := branching (S:=[g262,g137]) (c:=[0,0,12,0,0,264,0,0,261,0,0,0,2,0,0,0,0]) (by decide +kernel) (push w262 (push w137 emptyBook))
def g1478 : Family := [[5,8],[13,16]]
theorem w1478 : Wins g1478 := branching (S:=[g112,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,272,0,0,269]) (by decide +kernel) (push w112 (push w262 emptyBook))
def g1479 : Family := [[5,8],[2,12],[13,14,16]]
theorem w1479 : Wins g1479 := branching (S:=[g325,g288,g914,g1478,g817]) (c:=[0,0,12,0,0,264,0,0,261,0,0,0,2,514,770,0,1026]) (by decide +kernel) (push w325 (push w288 (push w914 (push w1478 (push w817 emptyBook)))))
def g1480 : Family := [[5,8],[2,12],[11,15],[13,14,15,16]]
theorem w1480 : Wins g1480 := branching (S:=[g1476,g868,g1477,g1479]) (c:=[0,0,12,0,0,264,0,0,261,0,0,527,2,527,527,779,527]) (by decide +kernel) (push w1476 (push w868 (push w1477 (push w1479 emptyBook))))
def g1481 : Family := [[5,7,8],[2,7,12],[4,7,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1481 : Wins g1481 := branching (S:=[g18,g1,g1480,g19,g20,g23,g24,g25,g26]) (c:=[0,0,7,0,263,7,0,516,775,0,0,7,1031,1287,1543,1799,2055]) (by decide +kernel) (push w18 (push w1 (push w1480 (push w19 (push w20 (push w23 (push w24 (push w25 (push w26 emptyBook)))))))))
def g1482 : Family := [[0,8],[0,2,10],[4,8,16],[13,14,15,16]]
theorem w1482 : Wins g1482 := branching (S:=[g104,g20,g1423,g42,g62,g63,g64,g1425]) (c:=[8,0,256,0,520,0,0,0,768,0,256,0,0,1024,1280,1536,1800]) (by decide +kernel) (push w104 (push w20 (push w1423 (push w42 (push w62 (push w63 (push w64 (push w1425 emptyBook))))))))
def g1483 : Family := [[0,8],[0,2,10],[4,8,12,16],[14,15,16]]
theorem w1483 : Wins g1483 := branching (S:=[g111,g23,g11,g43,g62,g67,g68,g69]) (c:=[8,0,256,0,512,0,0,0,768,0,256,0,1024,0,1280,1536,1792]) (by decide +kernel) (push w111 (push w23 (push w11 (push w43 (push w62 (push w67 (push w68 (push w69 emptyBook))))))))
def g1484 : Family := [[2,10],[13,15,16]]
theorem w1484 : Wins g1484 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,10,0,0,0,0,0,0,0,2,0,0,258,0,514,770]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g1485 : Family := [[0,8],[0,2,10],[4,8,12,16],[13,15,16]]
theorem w1485 : Wins g1485 := branching (S:=[g1484,g24,g13,g44,g63,g67,g72,g73]) (c:=[8,0,256,0,512,0,0,0,768,0,256,0,1024,1280,0,1536,1792]) (by decide +kernel) (push w1484 (push w24 (push w13 (push w44 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g1486 : Family := [[0,8],[0,2,10],[4,8,12,16],[13,14,16]]
theorem w1486 : Wins g1486 := branching (S:=[g114,g25,g15,g45,g64,g68,g72,g76]) (c:=[8,0,256,0,512,0,0,0,768,0,256,0,1024,1280,1536,0,1792]) (by decide +kernel) (push w114 (push w25 (push w15 (push w45 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g1487 : Family := [[0,2],[13,14,15]]
theorem w1487 : Wins g1487 := branching (S:=[g0,g10,g12,g14]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,256,512,768,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
def g1488 : Family := [[0,2,10],[14,15]]
theorem w1488 : Wins g1488 := branching (S:=[g10,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1424 emptyBook))
def g1489 : Family := [[0,10]]
theorem w1489 : Wins g1489 := branching (S:=[[]]) (c:=[10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g1490 : Family := [[0,2,10],[2,7,12],[4,7,10,13]]
theorem w1490 : Wins g1490 := branching (S:=[g109,g1489,g500,g92,g503,g78]) (c:=[2,0,263,0,514,0,0,770,0,0,1026,0,2,1282,0,0,0]) (by decide +kernel) (push w109 (push w1489 (push w500 (push w92 (push w503 (push w78 emptyBook))))))
def g1491 : Family := [[0,2,10],[13,14]]
theorem w1491 : Wins g1491 := branching (S:=[g14,g1424]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1424 emptyBook))
def g1492 : Family := [[0,2,10],[2,7,12],[4,7,10,13],[7,11,15],[13,14,15]]
theorem w1492 : Wins g1492 := branching (S:=[g115,g1272,g1425,g1466,g1487,g1488,g1490,g1491]) (c:=[2,0,263,0,519,0,0,770,0,0,1031,519,519,1287,1551,1799,0]) (by decide +kernel) (push w115 (push w1272 (push w1425 (push w1466 (push w1487 (push w1488 (push w1490 (push w1491 emptyBook))))))))
def g1493 : Family := [[0,8],[5,7,8],[0,2,10],[2,7,12],[4,7,10,13],[7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w1493 : Wins g1493 := branching (S:=[g116,g1456,g1426,g1451,g1467,g1475,g1481,g1482,g1483,g1485,g1486,g1492]) (c:=[8,0,256,0,519,775,0,1032,1280,0,1536,775,1799,2055,2311,2567,2824]) (by decide +kernel) (push w116 (push w1456 (push w1426 (push w1451 (push w1467 (push w1475 (push w1481 (push w1482 (push w1483 (push w1485 (push w1486 (push w1492 emptyBook))))))))))))
def g1494 : Family := [[6,10],[4,10,13]]
theorem w1494 : Wins g1494 := branching (S:=[[],g121]) (c:=[0,0,0,0,10,0,10,0,0,0,262,0,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1495 : Family := [[6,10],[4,10,13],[13,14,16]]
theorem w1495 : Wins g1495 := branching (S:=[g7,g124,g37,g112,g14]) (c:=[0,0,0,0,10,0,10,0,0,0,262,0,0,522,778,0,1034]) (by decide +kernel) (push w7 (push w124 (push w37 (push w112 (push w14 emptyBook)))))
def g1496 : Family := [[6,10],[4,10,13],[11,15],[13,14,15,16]]
theorem w1496 : Wins g1496 := branching (S:=[g106,g125,g1494,g118,g1458,g1495,g601]) (c:=[0,0,0,0,10,0,10,0,0,0,262,527,0,778,1034,1291,1546]) (by decide +kernel) (push w106 (push w125 (push w1494 (push w118 (push w1458 (push w1495 (push w601 emptyBook)))))))
def g1497 : Family := [[2,6,10],[2,12],[4,10,13]]
theorem w1497 : Wins g1497 := branching (S:=[g1494,g117,g92,g121,g93]) (c:=[0,0,12,0,258,0,514,0,0,0,770,0,514,1026,0,0,0]) (by decide +kernel) (push w1494 (push w117 (push w92 (push w121 (push w93 emptyBook)))))
def g1498 : Family := [[2,6,10],[2,12],[4,10,13],[13,14,16]]
theorem w1498 : Wins g1498 := branching (S:=[g1495,g119,g38,g124,g1222,g1463,g840]) (c:=[0,0,12,0,258,0,514,0,0,0,770,0,514,1026,1282,0,1538]) (by decide +kernel) (push w1495 (push w119 (push w38 (push w124 (push w1222 (push w1463 (push w840 emptyBook)))))))
def g1499 : Family := [[2,6,10],[2,12],[4,10,13],[11,15],[13,14,15,16]]
theorem w1499 : Wins g1499 := branching (S:=[g1496,g120,g94,g125,g1497,g1462,g1464,g1498,g1466]) (c:=[0,0,12,0,258,0,514,0,0,0,770,1039,514,1282,1538,1803,2050]) (by decide +kernel) (push w1496 (push w120 (push w94 (push w125 (push w1497 (push w1462 (push w1464 (push w1498 (push w1466 emptyBook)))))))))
def g1500 : Family := [[6,8],[11,15]]
theorem w1500 : Wins g1500 := branching (S:=[g91,g523]) (c:=[0,0,0,0,0,0,8,0,6,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w523 emptyBook))
def g1501 : Family := [[5,6],[11,15]]
theorem w1501 : Wins g1501 := branching (S:=[g91,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w195 emptyBook))
def g1502 : Family := [[5,6,8],[11,15],[14,15,16]]
theorem w1502 : Wins g1502 := branching (S:=[g523,g262,g195,g33,g318]) (c:=[0,0,0,0,0,15,271,0,527,0,0,783,0,0,783,1035,783]) (by decide +kernel) (push w523 (push w262 (push w195 (push w33 (push w318 emptyBook)))))
def g1503 : Family := [[5,6,8],[10,13],[13,14,16]]
theorem w1503 : Wins g1503 := branching (S:=[g523,g262,g195,g33,g318]) (c:=[0,0,0,0,0,13,269,0,525,0,781,0,0,1034,781,0,781]) (by decide +kernel) (push w523 (push w262 (push w195 (push w33 (push w318 emptyBook)))))
def g1504 : Family := [[5,6,8],[10,13],[11,15],[13,14,15,16]]
theorem w1504 : Wins g1504 := branching (S:=[g1500,g782,g1501,g572,g687,g1502,g1503]) (c:=[0,0,0,0,0,13,269,0,525,0,781,1039,0,1290,781,1547,781]) (by decide +kernel) (push w1500 (push w782 (push w1501 (push w572 (push w687 (push w1502 (push w1503 emptyBook)))))))
def g1505 : Family := [[0,6],[11,15]]
theorem w1505 : Wins g1505 := branching (S:=[g91,g1354]) (c:=[6,0,0,0,0,0,0,0,0,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w1354 emptyBook))
def g1506 : Family := [[0,6,10],[4,10,13]]
theorem w1506 : Wins g1506 := branching (S:=[[],g121]) (c:=[10,0,0,0,10,0,10,0,0,0,256,0,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w121 emptyBook))
def g1507 : Family := [[0,6,10],[4,10,13],[13,14,16]]
theorem w1507 : Wins g1507 := branching (S:=[g7,g1354,g37,g1256]) (c:=[10,0,0,0,10,0,10,0,0,0,269,0,0,522,781,0,781]) (by decide +kernel) (push w7 (push w1354 (push w37 (push w1256 emptyBook))))
def g1508 : Family := [[0,6,10],[4,10,13],[11,15],[13,14,15,16]]
theorem w1508 : Wins g1508 := branching (S:=[g106,g1505,g1506,g118,g1507]) (c:=[10,0,0,0,10,0,10,0,0,0,269,527,0,778,527,1035,527]) (by decide +kernel) (push w106 (push w1505 (push w1506 (push w118 (push w1507 emptyBook)))))
def g1509 : Family := [[5,6],[4,10,13],[13,14,16]]
theorem w1509 : Wins g1509 := branching (S:=[g195,g38,g920]) (c:=[0,0,0,0,13,262,261,0,0,0,13,0,0,516,13,0,13]) (by decide +kernel) (push w195 (push w38 (push w920 emptyBook)))
def g1510 : Family := [[5,6],[4,10,13],[11,15],[13,14,15,16]]
theorem w1510 : Wins g1510 := branching (S:=[g1501,g94,g895,g898,g1509]) (c:=[0,0,0,0,13,262,261,0,0,0,13,527,0,783,527,1035,527]) (by decide +kernel) (push w1501 (push w94 (push w895 (push w898 (push w1509 emptyBook)))))
def g1511 : Family := [[5,6,8],[4,13],[13,14,16]]
theorem w1511 : Wins g1511 := branching (S:=[g33,g523,g262,g195,g318]) (c:=[0,0,0,0,13,269,525,0,781,0,0,0,0,1028,13,0,13]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 (push w318 emptyBook)))))
def g1512 : Family := [[5,6,8],[4,13],[11,15],[13,14,15,16]]
theorem w1512 : Wins g1512 := branching (S:=[g572,g1500,g782,g1501,g889,g1502,g1511]) (c:=[0,0,0,0,13,269,525,0,781,0,0,1039,0,1284,13,1547,13]) (by decide +kernel) (push w572 (push w1500 (push w782 (push w1501 (push w889 (push w1502 (push w1511 emptyBook)))))))
def g1513 : Family := [[0,8],[5,6,8],[0,6,10],[4,10,13]]
theorem w1513 : Wins g1513 := branching (S:=[g1494,g687,g1506,g607,g895,g889,g837]) (c:=[8,0,0,0,256,520,768,0,1024,0,1280,0,0,1536,0,0,0]) (by decide +kernel) (push w1494 (push w687 (push w1506 (push w607 (push w895 (push w889 (push w837 emptyBook)))))))
def g1514 : Family := [[5,6,8],[4,10],[14,16]]
theorem w1514 : Wins g1514 := branching (S:=[g318,g919,g914,g920,g837]) (c:=[0,0,0,0,10,260,516,0,772,0,4,0,0,0,1040,0,1038]) (by decide +kernel) (push w318 (push w919 (push w914 (push w920 (push w837 emptyBook)))))
def g1515 : Family := [[5,6,8],[4,10],[11,15],[14,15,16]]
theorem w1515 : Wins g1515 := branching (S:=[g1502,g897,g797,g898,g837,g1514]) (c:=[0,0,0,0,10,271,527,0,783,0,4,1039,0,0,1039,1291,1039]) (by decide +kernel) (push w1502 (push w897 (push w797 (push w898 (push w837 (push w1514 emptyBook))))))
def g1516 : Family := [[5,6,8],[4,10,13],[13,16]]
theorem w1516 : Wins g1516 := branching (S:=[g33,g523,g262,g195,g837]) (c:=[0,0,0,0,13,269,525,0,781,0,13,0,0,1040,0,0,13]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 (push w837 emptyBook)))))
def g1517 : Family := [[5,6,8],[4,10,13],[11,15],[13,15,16]]
theorem w1517 : Wins g1517 := branching (S:=[g572,g894,g607,g895,g893,g837,g1516]) (c:=[0,0,0,0,13,271,527,0,783,0,13,1039,0,1295,0,1547,1039]) (by decide +kernel) (push w572 (push w894 (push w607 (push w895 (push w893 (push w837 (push w1516 emptyBook)))))))
def g1518 : Family := [[5,6,8],[4,10,13],[13,14]]
theorem w1518 : Wins g1518 := branching (S:=[g33,g523,g262,g195,g837]) (c:=[0,0,0,0,13,269,525,0,781,0,13,0,0,1038,13,0,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 (push w837 emptyBook)))))
def g1519 : Family := [[0,8],[5,6,8],[0,6,10],[4,10,13],[13,14,16]]
theorem w1519 : Wins g1519 := branching (S:=[g1495,g1503,g1507,g1454,g1509,g1511,g1514,g1516,g1518]) (c:=[8,0,0,0,256,520,768,0,1024,0,1280,0,0,1536,1792,0,2048]) (by decide +kernel) (push w1495 (push w1503 (push w1507 (push w1454 (push w1509 (push w1511 (push w1514 (push w1516 (push w1518 emptyBook)))))))))
def g1520 : Family := [[5,6,8],[4,10,13],[11,15],[13,14,15]]
theorem w1520 : Wins g1520 := branching (S:=[g572,g894,g607,g895,g893,g837,g1518]) (c:=[0,0,0,0,13,271,527,0,783,0,13,1039,0,1295,1039,1547,0]) (by decide +kernel) (push w572 (push w894 (push w607 (push w895 (push w893 (push w837 (push w1518 emptyBook)))))))
def g1521 : Family := [[0,8],[5,6,8],[0,6,10],[4,10,13],[11,15],[13,14,15,16]]
theorem w1521 : Wins g1521 := branching (S:=[g1496,g1504,g1508,g1455,g1510,g1512,g1513,g1515,g1517,g1519,g1520]) (c:=[8,0,0,0,256,520,768,0,1024,0,1280,1551,0,1792,2048,2315,2560]) (by decide +kernel) (push w1496 (push w1504 (push w1508 (push w1455 (push w1510 (push w1512 (push w1513 (push w1515 (push w1517 (push w1519 (push w1520 emptyBook)))))))))))
def g1522 : Family := [[0,6,10],[10,13]]
theorem w1522 : Wins g1522 := branching (S:=[[],g1354]) (c:=[10,0,0,0,0,0,10,0,0,0,269,0,0,10,0,0,0]) (by decide +kernel) (push noGoals (push w1354 emptyBook))
def g1523 : Family := [[0,6,10],[10,13],[13,14,16]]
theorem w1523 : Wins g1523 := branching (S:=[g7,g1354,g37,g1256]) (c:=[10,0,0,0,0,0,10,0,0,0,269,0,0,522,781,0,781]) (by decide +kernel) (push w7 (push w1354 (push w37 (push w1256 emptyBook))))
def g1524 : Family := [[0,6,10],[10,13],[11,15],[13,14,15,16]]
theorem w1524 : Wins g1524 := branching (S:=[g106,g1505,g1522,g118,g1458,g1523,g601]) (c:=[10,0,0,0,0,0,10,0,0,0,269,527,0,778,1034,1291,1546]) (by decide +kernel) (push w106 (push w1505 (push w1522 (push w118 (push w1458 (push w1523 (push w601 emptyBook)))))))
def g1525 : Family := [[0,2,6],[2,12]]
theorem w1525 : Wins g1525 := branching (S:=[[],g1354]) (c:=[2,0,268,0,0,0,2,0,0,0,0,0,2,0,0,0,0]) (by decide +kernel) (push noGoals (push w1354 emptyBook))
def g1526 : Family := [[0,2,6],[2,12],[11,15]]
theorem w1526 : Wins g1526 := branching (S:=[g91,g1505,g1525]) (c:=[2,0,268,0,0,0,2,0,0,0,0,527,2,0,0,523,0]) (by decide +kernel) (push w91 (push w1505 (push w1525 emptyBook)))
def g1527 : Family := [[0,2,6,10],[2,12],[10,13]]
theorem w1527 : Wins g1527 := branching (S:=[g117,g1522,g1525,g137]) (c:=[2,0,268,0,0,0,2,0,0,0,525,0,2,778,0,0,0]) (by decide +kernel) (push w117 (push w1522 (push w1525 (push w137 emptyBook))))
def g1528 : Family := [[0,6,10],[11,15]]
theorem w1528 : Wins g1528 := branching (S:=[g91,g1256]) (c:=[6,0,0,0,0,0,0,0,0,0,0,271,0,0,0,267,0]) (by decide +kernel) (push w91 (push w1256 emptyBook))
def g1529 : Family := [[0,2,6,10],[2,12]]
theorem w1529 : Wins g1529 := branching (S:=[[],g1256]) (c:=[2,0,268,0,0,0,2,0,0,0,2,0,2,0,0,0,0]) (by decide +kernel) (push noGoals (push w1256 emptyBook))
def g1530 : Family := [[0,2,6,10],[2,12],[11,15]]
theorem w1530 : Wins g1530 := branching (S:=[g91,g1528,g1529]) (c:=[2,0,268,0,0,0,2,0,0,0,2,527,2,0,0,523,0]) (by decide +kernel) (push w91 (push w1528 (push w1529 emptyBook)))
def g1531 : Family := [[0,2,6,10],[2,12],[10,13],[13,14,16]]
theorem w1531 : Wins g1531 := branching (S:=[g119,g1523,g1525,g916,g1529]) (c:=[2,0,268,0,0,0,2,0,0,0,525,0,2,778,1037,0,1037]) (by decide +kernel) (push w119 (push w1523 (push w1525 (push w916 (push w1529 emptyBook)))))
def g1532 : Family := [[0,2,6,10],[2,12],[10,13],[11,15],[13,14,15,16]]
theorem w1532 : Wins g1532 := branching (S:=[g120,g1524,g1526,g1527,g1472,g1530,g1531]) (c:=[2,0,268,0,0,0,2,0,0,0,525,783,2,1034,1293,1547,1293]) (by decide +kernel) (push w120 (push w1524 (push w1526 (push w1527 (push w1472 (push w1530 (push w1531 emptyBook)))))))
def g1533 : Family := [[0,2,6,10],[2,12],[4,10,13]]
theorem w1533 : Wins g1533 := branching (S:=[g92,g1506,g117,g121,g93]) (c:=[2,0,268,0,514,0,2,0,0,0,770,0,2,1026,0,0,0]) (by decide +kernel) (push w92 (push w1506 (push w117 (push w121 (push w93 emptyBook)))))
def g1534 : Family := [[0,6,10],[4,10]]
theorem w1534 : Wins g1534 := branching (S:=[[],g1354]) (c:=[10,0,0,0,10,0,10,0,0,0,260,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w1354 emptyBook))
def g1535 : Family := [[0,2,6,10],[2,12],[4,10]]
theorem w1535 : Wins g1535 := branching (S:=[g93,g1534,g137,g1525]) (c:=[2,0,268,0,522,0,2,0,0,0,772,0,2,0,0,0,0]) (by decide +kernel) (push w93 (push w1534 (push w137 (push w1525 emptyBook))))
def g1536 : Family := [[0,2,6,10],[2,12],[4,10,13],[13,14,16]]
theorem w1536 : Wins g1536 := branching (S:=[g38,g1507,g1529,g124,g1222]) (c:=[2,0,268,0,525,0,2,0,0,0,770,0,2,1026,525,0,525]) (by decide +kernel) (push w38 (push w1507 (push w1529 (push w124 (push w1222 emptyBook)))))
def g1537 : Family := [[0,2,6,10],[2,12],[4,10,13],[11,15],[13,14,15,16]]
theorem w1537 : Wins g1537 := branching (S:=[g94,g1508,g120,g125,g1533,g1535,g1536]) (c:=[2,0,268,0,514,0,2,0,0,0,770,1039,2,1295,1039,1547,1039]) (by decide +kernel) (push w94 (push w1508 (push w120 (push w125 (push w1533 (push w1535 (push w1536 emptyBook)))))))
def g1538 : Family := [[5,6],[11,15],[14,15,16]]
theorem w1538 : Wins g1538 := branching (S:=[g118,g195,g920]) (c:=[0,0,0,0,0,6,5,0,0,0,0,271,0,0,271,523,271]) (by decide +kernel) (push w118 (push w195 (push w920 emptyBook)))
def g1539 : Family := [[5,6],[10,13],[13,14,16]]
theorem w1539 : Wins g1539 := branching (S:=[g119,g195,g920]) (c:=[0,0,0,0,0,6,5,0,0,0,269,0,0,522,269,0,269]) (by decide +kernel) (push w119 (push w195 (push w920 emptyBook)))
def g1540 : Family := [[5,6],[10,13],[11,15],[13,14,15,16]]
theorem w1540 : Wins g1540 := branching (S:=[g120,g1501,g689,g1538,g1539]) (c:=[0,0,0,0,0,6,5,0,0,0,269,527,0,778,269,1035,269]) (by decide +kernel) (push w120 (push w1501 (push w689 (push w1538 (push w1539 emptyBook)))))
def g1541 : Family := [[5,6],[11,15],[13,14,15,16]]
theorem w1541 : Wins g1541 := branching (S:=[g106,g195,g616]) (c:=[0,0,0,0,0,6,5,0,0,0,0,271,0,271,271,523,271]) (by decide +kernel) (push w106 (push w195 (push w616 emptyBook)))
def g1542 : Family := [[5,6],[2,12]]
theorem w1542 : Wins g1542 := branching (S:=[g195,g137]) (c:=[0,0,12,0,0,262,261,0,0,0,0,0,2,0,0,0,0]) (by decide +kernel) (push w195 (push w137 emptyBook))
def g1543 : Family := [[5,6],[13,16]]
theorem w1543 : Wins g1543 := branching (S:=[g112,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,272,0,0,269]) (by decide +kernel) (push w112 (push w195 emptyBook))
def g1544 : Family := [[5,6],[2,12],[13,14,16]]
theorem w1544 : Wins g1544 := branching (S:=[g616,g288,g920,g1543,g938]) (c:=[0,0,12,0,0,262,261,0,0,0,0,0,2,514,770,0,1026]) (by decide +kernel) (push w616 (push w288 (push w920 (push w1543 (push w938 emptyBook)))))
def g1545 : Family := [[5,6],[2,12],[11,15],[13,14,15,16]]
theorem w1545 : Wins g1545 := branching (S:=[g1541,g868,g1542,g1544]) (c:=[0,0,12,0,0,262,261,0,0,0,0,527,2,527,527,779,527]) (by decide +kernel) (push w1541 (push w868 (push w1542 (push w1544 emptyBook))))
def g1546 : Family := [[5,6],[4,10,13],[4,16]]
theorem w1546 : Wins g1546 := branching (S:=[g689,g1468,g195]) (c:=[0,0,0,0,16,262,261,0,0,0,516,0,0,516,0,0,516]) (by decide +kernel) (push w689 (push w1468 (push w195 emptyBook)))
def g1547 : Family := [[5,6],[2,12],[4,10,13],[4,12,16]]
theorem w1547 : Wins g1547 := branching (S:=[g895,g689,g1469,g1542,g1546]) (c:=[0,0,12,0,268,518,517,0,0,0,772,0,1026,772,0,0,12]) (by decide +kernel) (push w895 (push w689 (push w1469 (push w1542 (push w1546 emptyBook)))))
def g1548 : Family := [[5,6],[10,13],[11,15]]
theorem w1548 : Wins g1548 := branching (S:=[g562,g1501,g689]) (c:=[0,0,0,0,0,6,5,0,0,0,269,527,0,266,0,523,0]) (by decide +kernel) (push w562 (push w1501 (push w689 emptyBook)))
def g1549 : Family := [[5,6],[11,15],[13,15,16]]
theorem w1549 : Wins g1549 := branching (S:=[g1458,g195,g1543]) (c:=[0,0,0,0,0,6,5,0,0,0,0,271,0,271,0,523,271]) (by decide +kernel) (push w1458 (push w195 (push w1543 emptyBook)))
def g1550 : Family := [[5,6],[4,10,13],[4,16],[13,14,16]]
theorem w1550 : Wins g1550 := branching (S:=[g689,g1470,g616,g920,g895,g938]) (c:=[0,0,0,0,16,262,261,0,0,0,516,0,0,772,1040,0,1284]) (by decide +kernel) (push w689 (push w1470 (push w616 (push w920 (push w895 (push w938 emptyBook))))))
def g1551 : Family := [[5,6],[11,15],[13,14,15]]
theorem w1551 : Wins g1551 := branching (S:=[g601,g195,g938]) (c:=[0,0,0,0,0,6,5,0,0,0,0,271,0,271,271,523,0]) (by decide +kernel) (push w601 (push w195 (push w938 emptyBook)))
def g1552 : Family := [[5,6],[4,10,13],[11,15],[4,16],[13,14,15,16]]
theorem w1552 : Wins g1552 := branching (S:=[g1548,g1471,g1541,g1546,g1538,g1549,g1550,g1551]) (c:=[0,0,0,0,16,262,261,0,0,0,516,783,0,1028,1284,1547,1796]) (by decide +kernel) (push w1548 (push w1471 (push w1541 (push w1546 (push w1538 (push w1549 (push w1550 (push w1551 emptyBook))))))))
def g1553 : Family := [[5,6],[2,12],[14,16]]
theorem w1553 : Wins g1553 := branching (S:=[g920,g916,g1542]) (c:=[0,0,12,0,0,262,261,0,0,0,0,0,2,0,528,0,526]) (by decide +kernel) (push w920 (push w916 (push w1542 emptyBook)))
def g1554 : Family := [[5,6],[2,12],[11,15],[14,15,16]]
theorem w1554 : Wins g1554 := branching (S:=[g1538,g1472,g1542,g1553]) (c:=[0,0,12,0,0,262,261,0,0,0,0,527,2,0,527,779,527]) (by decide +kernel) (push w1538 (push w1472 (push w1542 (push w1553 emptyBook))))
def g1555 : Family := [[5,6],[4,10,13],[13,16]]
theorem w1555 : Wins g1555 := branching (S:=[g195,g1463,g898]) (c:=[0,0,0,0,13,262,261,0,0,0,13,0,0,528,0,0,13]) (by decide +kernel) (push w195 (push w1463 (push w898 emptyBook)))
def g1556 : Family := [[5,6],[4,10,13],[11,15],[13,15,16]]
theorem w1556 : Wins g1556 := branching (S:=[g1501,g1464,g895,g898,g1555]) (c:=[0,0,0,0,13,262,261,0,0,0,13,527,0,783,0,1035,527]) (by decide +kernel) (push w1501 (push w1464 (push w895 (push w898 (push w1555 emptyBook)))))
def g1557 : Family := [[5,6],[4,10,13],[13,14]]
theorem w1557 : Wins g1557 := branching (S:=[g195,g840,g898]) (c:=[0,0,0,0,13,262,261,0,0,0,13,0,0,526,13,0,0]) (by decide +kernel) (push w195 (push w840 (push w898 emptyBook)))
def g1558 : Family := [[5,6],[2,12],[4,10,13],[4,12,16],[13,14,16]]
theorem w1558 : Wins g1558 := branching (S:=[g1509,g1539,g1473,g1544,g1550,g1553,g1555,g1557]) (c:=[0,0,12,0,268,518,517,0,0,0,772,0,1026,1284,1548,0,1804]) (by decide +kernel) (push w1509 (push w1539 (push w1473 (push w1544 (push w1550 (push w1553 (push w1555 (push w1557 emptyBook))))))))
def g1559 : Family := [[5,6],[4,10,13],[11,15],[13,14,15]]
theorem w1559 : Wins g1559 := branching (S:=[g1501,g1466,g895,g898,g1557]) (c:=[0,0,0,0,13,262,261,0,0,0,13,527,0,783,527,1035,0]) (by decide +kernel) (push w1501 (push w1466 (push w895 (push w898 (push w1557 emptyBook)))))
def g1560 : Family := [[5,6],[2,12],[4,10,13],[11,15],[4,12,16],[13,14,15,16]]
theorem w1560 : Wins g1560 := branching (S:=[g1510,g1540,g1474,g1545,g1547,g1552,g1554,g1556,g1558,g1559]) (c:=[0,0,12,0,268,518,517,0,0,0,772,1039,1282,1540,1804,2059,2316]) (by decide +kernel) (push w1510 (push w1540 (push w1474 (push w1545 (push w1547 (push w1552 (push w1554 (push w1556 (push w1558 (push w1559 emptyBook))))))))))
def g1561 : Family := [[0,6],[4,13]]
theorem w1561 : Wins g1561 := branching (S:=[g121,g1354]) (c:=[6,0,0,0,269,0,0,0,0,0,0,0,0,260,0,0,0]) (by decide +kernel) (push w121 (push w1354 emptyBook))
def g1562 : Family := [[0,6],[14,16]]
theorem w1562 : Wins g1562 := branching (S:=[g37,g1354]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w1354 emptyBook))
def g1563 : Family := [[0,6],[11,15],[14,15,16]]
theorem w1563 : Wins g1563 := branching (S:=[g118,g1354,g1562]) (c:=[6,0,0,0,0,0,0,0,0,0,0,271,0,0,271,523,271]) (by decide +kernel) (push w118 (push w1354 (push w1562 emptyBook)))
def g1564 : Family := [[0,6],[4,13],[13,14,16]]
theorem w1564 : Wins g1564 := branching (S:=[g124,g1354,g1562]) (c:=[6,0,0,0,269,0,0,0,0,0,0,0,0,516,269,0,269]) (by decide +kernel) (push w124 (push w1354 (push w1562 emptyBook)))
def g1565 : Family := [[0,6],[4,13],[11,15],[13,14,15,16]]
theorem w1565 : Wins g1565 := branching (S:=[g125,g1505,g1561,g1563,g1564]) (c:=[6,0,0,0,269,0,0,0,0,0,0,527,0,772,269,1035,269]) (by decide +kernel) (push w125 (push w1505 (push w1561 (push w1563 (push w1564 emptyBook)))))
def g1566 : Family := [[0,2,6],[2,12],[4,13]]
theorem w1566 : Wins g1566 := branching (S:=[g121,g1561,g1525]) (c:=[2,0,268,0,525,0,2,0,0,0,0,0,2,516,0,0,0]) (by decide +kernel) (push w121 (push w1561 (push w1525 emptyBook)))
def g1567 : Family := [[0,2,6],[2,12],[14,16]]
theorem w1567 : Wins g1567 := branching (S:=[g37,g1562,g1525]) (c:=[2,0,268,0,0,0,2,0,0,0,0,0,2,0,528,0,526]) (by decide +kernel) (push w37 (push w1562 (push w1525 emptyBook)))
def g1568 : Family := [[0,2,6],[2,12],[11,15],[14,15,16]]
theorem w1568 : Wins g1568 := branching (S:=[g118,g1563,g1525,g1567]) (c:=[2,0,268,0,0,0,2,0,0,0,0,527,2,0,527,779,527]) (by decide +kernel) (push w118 (push w1563 (push w1525 (push w1567 emptyBook))))
def g1569 : Family := [[0,2,6],[2,12],[4,13],[13,14,16]]
theorem w1569 : Wins g1569 := branching (S:=[g124,g1564,g1525,g1567]) (c:=[2,0,268,0,525,0,2,0,0,0,0,0,2,772,525,0,525]) (by decide +kernel) (push w124 (push w1564 (push w1525 (push w1567 emptyBook))))
def g1570 : Family := [[0,2,6],[2,12],[4,13],[11,15],[13,14,15,16]]
theorem w1570 : Wins g1570 := branching (S:=[g125,g1565,g1526,g1566,g1568,g1569]) (c:=[2,0,268,0,525,0,2,0,0,0,0,783,2,1028,525,1291,525]) (by decide +kernel) (push w125 (push w1565 (push w1526 (push w1566 (push w1568 (push w1569 emptyBook))))))
def g1571 : Family := [[0,8],[5,6,8],[4,10,13],[4,8,16]]
theorem w1571 : Wins g1571 := branching (S:=[g92,g117,g1546,g121,g93]) (c:=[8,0,0,0,264,8,8,0,512,0,776,0,0,1032,0,0,8]) (by decide +kernel) (push w92 (push w117 (push w1546 (push w121 (push w93 emptyBook)))))
def g1572 : Family := [[0,8],[5,6,8],[0,2,6,10],[2,12],[4,10,13],[4,8,12,16]]
theorem w1572 : Wins g1572 := branching (S:=[g1497,g1513,g1527,g1533,g1461,g1547,g1566,g1571,g1535]) (c:=[8,0,268,0,520,776,1032,0,1280,0,1544,0,1794,2056,0,0,776]) (by decide +kernel) (push w1497 (push w1513 (push w1527 (push w1533 (push w1461 (push w1547 (push w1566 (push w1571 (push w1535 emptyBook)))))))))
def g1573 : Family := [[0,8],[5,6,8],[4,10,13],[4,8,16],[13,14,16]]
theorem w1573 : Wins g1573 := branching (S:=[g38,g119,g1550,g124,g1222,g1463,g840]) (c:=[8,0,0,0,264,8,8,0,512,0,776,0,0,1032,1288,0,1544]) (by decide +kernel) (push w38 (push w119 (push w1550 (push w124 (push w1222 (push w1463 (push w840 emptyBook)))))))
def g1574 : Family := [[0,8],[5,6,8],[4,10,13],[11,15],[4,8,16],[13,14,15,16]]
theorem w1574 : Wins g1574 := branching (S:=[g94,g120,g1552,g125,g1571,g1462,g1464,g1573,g1466]) (c:=[8,0,0,0,264,8,8,0,512,0,776,1039,0,1288,1544,1803,2056]) (by decide +kernel) (push w94 (push w120 (push w1552 (push w125 (push w1571 (push w1462 (push w1464 (push w1573 (push w1466 emptyBook)))))))))
def g1575 : Family := [[0,6,10],[4,10],[14,16]]
theorem w1575 : Wins g1575 := branching (S:=[g37,g1562,g1534]) (c:=[10,0,0,0,10,0,10,0,0,0,260,0,0,0,528,0,526]) (by decide +kernel) (push w37 (push w1562 (push w1534 emptyBook)))
def g1576 : Family := [[0,6,10],[4,10],[11,15],[14,15,16]]
theorem w1576 : Wins g1576 := branching (S:=[g118,g1563,g1534,g1575]) (c:=[10,0,0,0,10,0,10,0,0,0,260,527,0,0,527,779,527]) (by decide +kernel) (push w118 (push w1563 (push w1534 (push w1575 emptyBook))))
def g1577 : Family := [[0,2,6,10],[2,12],[4,10],[14,16]]
theorem w1577 : Wins g1577 := branching (S:=[g1222,g1575,g916,g1567,g1535]) (c:=[2,0,268,0,522,0,2,0,0,0,772,0,2,0,1040,0,1038]) (by decide +kernel) (push w1222 (push w1575 (push w916 (push w1567 (push w1535 emptyBook)))))
def g1578 : Family := [[0,2,6,10],[2,12],[4,10],[11,15],[14,15,16]]
theorem w1578 : Wins g1578 := branching (S:=[g1462,g1576,g1472,g1568,g1535,g1577]) (c:=[2,0,268,0,522,0,2,0,0,0,772,1039,2,0,1039,1291,1039]) (by decide +kernel) (push w1462 (push w1576 (push w1472 (push w1568 (push w1535 (push w1577 emptyBook))))))
def g1579 : Family := [[0,6,10],[4,10,13],[13,16]]
theorem w1579 : Wins g1579 := branching (S:=[g112,g1256,g1354,g1534]) (c:=[10,0,0,0,269,0,10,0,0,0,525,0,0,784,0,0,269]) (by decide +kernel) (push w112 (push w1256 (push w1354 (push w1534 emptyBook))))
def g1580 : Family := [[0,6,10],[4,10,13],[11,15],[13,15,16]]
theorem w1580 : Wins g1580 := branching (S:=[g1458,g1505,g1506,g1534,g1579]) (c:=[10,0,0,0,10,0,10,0,0,0,269,527,0,783,0,1035,527]) (by decide +kernel) (push w1458 (push w1505 (push w1506 (push w1534 (push w1579 emptyBook)))))
def g1581 : Family := [[0,2,6,10],[2,12],[4,10,13],[13,16]]
theorem w1581 : Wins g1581 := branching (S:=[g1463,g1579,g1529,g1525,g1535]) (c:=[2,0,268,0,525,0,2,0,0,0,781,0,2,1040,0,0,525]) (by decide +kernel) (push w1463 (push w1579 (push w1529 (push w1525 (push w1535 emptyBook)))))
def g1582 : Family := [[0,2,6,10],[2,12],[4,10,13],[11,15],[13,15,16]]
theorem w1582 : Wins g1582 := branching (S:=[g1464,g1580,g1530,g1526,g1533,g1535,g1581]) (c:=[2,0,268,0,525,0,2,0,0,0,781,1039,2,1295,0,1547,1039]) (by decide +kernel) (push w1464 (push w1580 (push w1530 (push w1526 (push w1533 (push w1535 (push w1581 emptyBook)))))))
def g1583 : Family := [[0,6,10],[4,10,13],[13,14]]
theorem w1583 : Wins g1583 := branching (S:=[g14,g1256,g1354,g1534]) (c:=[10,0,0,0,269,0,10,0,0,0,525,0,0,782,269,0,0]) (by decide +kernel) (push w14 (push w1256 (push w1354 (push w1534 emptyBook))))
def g1584 : Family := [[0,2,6,10],[2,12],[4,10,13],[13,14]]
theorem w1584 : Wins g1584 := branching (S:=[g840,g1583,g1529,g1525,g1535]) (c:=[2,0,268,0,525,0,2,0,0,0,781,0,2,1038,525,0,0]) (by decide +kernel) (push w840 (push w1583 (push w1529 (push w1525 (push w1535 emptyBook)))))
def g1585 : Family := [[0,8],[5,6,8],[0,2,6,10],[2,12],[4,10,13],[4,8,12,16],[13,14,16]]
theorem w1585 : Wins g1585 := branching (S:=[g1498,g1519,g1531,g1536,g1465,g1558,g1569,g1573,g1577,g1581,g1584]) (c:=[8,0,268,0,520,776,1032,0,1280,0,1544,0,1794,2056,2312,0,2568]) (by decide +kernel) (push w1498 (push w1519 (push w1531 (push w1536 (push w1465 (push w1558 (push w1569 (push w1573 (push w1577 (push w1581 (push w1584 emptyBook)))))))))))
def g1586 : Family := [[0,6,10],[4,10,13],[11,15],[13,14,15]]
theorem w1586 : Wins g1586 := branching (S:=[g601,g1505,g1506,g1534,g1583]) (c:=[10,0,0,0,10,0,10,0,0,0,269,527,0,783,527,1035,0]) (by decide +kernel) (push w601 (push w1505 (push w1506 (push w1534 (push w1583 emptyBook)))))
def g1587 : Family := [[0,2,6,10],[2,12],[4,10,13],[11,15],[13,14,15]]
theorem w1587 : Wins g1587 := branching (S:=[g1466,g1586,g1530,g1526,g1533,g1535,g1584]) (c:=[2,0,268,0,525,0,2,0,0,0,781,1039,2,1295,1039,1547,0]) (by decide +kernel) (push w1466 (push w1586 (push w1530 (push w1526 (push w1533 (push w1535 (push w1584 emptyBook)))))))
def g1588 : Family := [[0,8],[5,6,8],[0,2,6,10],[2,12],[4,10,13],[11,15],[4,8,12,16],[13,14,15,16]]
theorem w1588 : Wins g1588 := branching (S:=[g1499,g1521,g1532,g1537,g1467,g1560,g1570,g1572,g1574,g1578,g1582,g1585,g1587]) (c:=[8,0,268,0,520,776,1032,0,1280,0,1544,1807,2050,2312,2568,2827,3080]) (by decide +kernel) (push w1499 (push w1521 (push w1532 (push w1537 (push w1467 (push w1560 (push w1570 (push w1572 (push w1574 (push w1578 (push w1582 (push w1585 (push w1587 emptyBook)))))))))))))
def g1589 : Family := [[4,7,10,13],[7,15],[13,14,15,16]]
theorem w1589 : Wins g1589 := branching (S:=[g3,g92,g5,g109,g7]) (c:=[0,0,0,0,7,0,0,271,0,0,7,0,0,519,783,1031,783]) (by decide +kernel) (push w3 (push w92 (push w5 (push w109 (push w7 emptyBook)))))
def g1590 : Family := [[10,11],[4,16],[13,14,15,16]]
theorem w1590 : Wins g1590 := branching (S:=[g452,g42,g419]) (c:=[0,0,0,0,16,0,0,0,0,0,267,266,0,16,16,16,516]) (by decide +kernel) (push w452 (push w42 (push w419 emptyBook)))
def g1591 : Family := [[10,11,12],[4,12,16],[14,15,16]]
theorem w1591 : Wins g1591 := branching (S:=[g5,g452,g143,g10]) (c:=[0,0,0,0,12,0,0,0,0,0,12,12,272,0,528,528,780]) (by decide +kernel) (push w5 (push w452 (push w143 (push w10 emptyBook))))
def g1592 : Family := [[10,11,12],[4,12,16],[13,14,16]]
theorem w1592 : Wins g1592 := branching (S:=[g7,g452,g143,g14]) (c:=[0,0,0,0,12,0,0,0,0,0,12,12,272,528,528,0,780]) (by decide +kernel) (push w7 (push w452 (push w143 (push w14 emptyBook))))
def g1593 : Family := [[2,7,12],[10,11,12],[4,7,10,13],[7,11,15],[4,12,16],[13,14,15,16]]
theorem w1593 : Wins g1593 := branching (S:=[g110,g967,g94,g108,g1589,g1590,g1591,g113,g1592,g115]) (c:=[0,0,12,0,268,0,0,524,0,0,780,1036,1287,1543,1804,2055,2316]) (by decide +kernel) (push w110 (push w967 (push w94 (push w108 (push w1589 (push w1590 (push w1591 (push w113 (push w1592 (push w115 emptyBook))))))))))
def g1594 : Family := [[11,12],[4,12,16],[13,14,15,16]]
theorem w1594 : Wins g1594 := branching (S:=[g3,g42,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,0,0,12,267,524,780,1036,1292]) (by decide +kernel) (push w3 (push w42 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1595 : Family := [[6,9],[9,11,12],[4,12,16],[13,14,15,16]]
theorem w1595 : Wins g1595 := branching (S:=[g2,g19,g1594,g42,g43,g44,g45,g46]) (c:=[0,0,0,0,9,0,265,0,0,518,0,265,777,1033,1289,1545,1801]) (by decide +kernel) (push w2 (push w19 (push w1594 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1596 : Family := [[10,12],[4,12,16],[13,14,15,16]]
theorem w1596 : Wins g1596 := branching (S:=[g3,g42,g5,g6,g7,g0]) (c:=[0,0,0,0,12,0,0,0,0,0,12,0,266,524,780,1036,1292]) (by decide +kernel) (push w3 (push w42 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g1597 : Family := [[6,9],[9,10,12],[4,12,16],[13,14,15,16]]
theorem w1597 : Wins g1597 := branching (S:=[g2,g19,g1596,g42,g43,g44,g45,g46]) (c:=[0,0,0,0,9,0,265,0,0,518,265,0,777,1033,1289,1545,1801]) (by decide +kernel) (push w2 (push w19 (push w1596 (push w42 (push w43 (push w44 (push w45 (push w46 emptyBook))))))))
def g1598 : Family := [[4,16],[14,15,16]]
theorem w1598 : Wins g1598 := branching (S:=[[],g10]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,0,0,16,16,260]) (by decide +kernel) (push noGoals (push w10 emptyBook))
def g1599 : Family := [[4,16],[13,15,16]]
theorem w1599 : Wins g1599 := branching (S:=[[],g12]) (c:=[0,0,0,0,16,0,0,0,0,0,0,0,0,16,0,16,260]) (by decide +kernel) (push noGoals (push w12 emptyBook))
end StripBook.Higher.Jagged.Sharp
