import X12
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g2600 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12]]
theorem w2600 : Wins g2600 := branching (S:=[g379,g1373,g130,g2598,g2599,g2586]) (c:=[3,0,256,512,0,0,768,0,256,1027,0,1289,1289,0,0,0,0]) (by decide +kernel) (push w379 (push w1373 (push w130 (push w2598 (push w2599 (push w2586 emptyBook))))))
def g2601 : Family := [[3,6,9],[9,11,12],[4,8,12]]
theorem w2601 : Wins g2601 := branching (S:=[g22,g1251,g1286,g240]) (c:=[0,0,0,9,268,0,9,0,268,524,0,9,777,0,0,0,0]) (by decide +kernel) (push w22 (push w1251 (push w1286 (push w240 emptyBook))))
def g2602 : Family := [[3,6,9],[9,11,12],[4,8,12],[14,15]]
theorem w2602 : Wins g2602 := branching (S:=[g69,g1264,g1404,g413,g2601]) (c:=[0,0,0,9,268,0,9,0,268,524,0,9,777,0,1039,1038,0]) (by decide +kernel) (push w69 (push w1264 (push w1404 (push w413 (push w2601 emptyBook)))))
def g2603 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[4,8,12,16],[14,15,16]]
theorem w2603 : Wins g2603 := branching (S:=[g381,g1374,g1696,g1832,g2060,g2576,g2537,g2587,g2592,g2600,g2602]) (c:=[3,0,256,512,768,0,1024,0,1280,1539,0,1801,2057,0,2320,2320,2560]) (by decide +kernel) (push w381 (push w1374 (push w1696 (push w1832 (push w2060 (push w2576 (push w2537 (push w2587 (push w2592 (push w2600 (push w2602 emptyBook)))))))))))
def g2604 : Family := [[2,6],[13,15]]
theorem w2604 : Wins g2604 := branching (S:=[g12,g213]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w213 emptyBook))
def g2605 : Family := [[2,6],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w2605 : Wins g2605 := branching (S:=[g71,g216,g214,g379,g2604]) (c:=[0,0,6,0,268,0,2,0,268,268,0,268,528,784,0,784,1036]) (by decide +kernel) (push w71 (push w216 (push w214 (push w379 (push w2604 emptyBook)))))
def g2606 : Family := [[3,9],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w2606 : Wins g2606 := branching (S:=[g24,g13,g44,g1709,g63,g67,g72,g73]) (c:=[0,0,0,9,265,0,0,0,521,771,0,9,1033,1289,0,1545,1801]) (by decide +kernel) (push w24 (push w13 (push w44 (push w1709 (push w63 (push w67 (push w72 (push w73 emptyBook))))))))
def g2607 : Family := [[0,2,6],[13,16]]
theorem w2607 : Wins g2607 := branching (S:=[g112,g1671]) (c:=[2,0,0,0,0,0,0,0,0,0,0,0,0,272,0,0,269]) (by decide +kernel) (push w112 (push w1671 emptyBook))
def g2608 : Family := [[0,2,6],[11,12],[4,8,12,16],[13,15,16]]
theorem w2608 : Wins g2608 := branching (S:=[g216,g1360,g1688,g1769,g2531,g2535,g2607,g1960]) (c:=[12,0,268,0,524,0,780,0,524,0,0,524,1035,1292,0,1548,1804]) (by decide +kernel) (push w216 (push w1360 (push w1688 (push w1769 (push w2531 (push w2535 (push w2607 (push w1960 emptyBook))))))))
def g2609 : Family := [[3,6,9],[9,11,12],[4,8,12],[13,15]]
theorem w2609 : Wins g2609 := branching (S:=[g73,g1267,g1409,g415,g2601]) (c:=[0,0,0,9,268,0,9,0,268,524,0,9,777,1039,0,1037,0]) (by decide +kernel) (push w73 (push w1267 (push w1409 (push w415 (push w2601 emptyBook)))))
def g2610 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[4,8,12,16],[13,15,16]]
theorem w2610 : Wins g2610 := branching (S:=[g2605,g1375,g1710,g1834,g2606,g2577,g2608,g2588,g2593,g2600,g2609]) (c:=[3,0,256,512,768,0,1024,0,1280,1539,0,1801,2057,2320,0,2320,2560]) (by decide +kernel) (push w2605 (push w1375 (push w1710 (push w1834 (push w2606 (push w2577 (push w2608 (push w2588 (push w2593 (push w2600 (push w2609 emptyBook)))))))))))
def g2611 : Family := [[2,6],[13,14]]
theorem w2611 : Wins g2611 := branching (S:=[g14,g213]) (c:=[0,0,6,0,0,0,2,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w213 emptyBook))
def g2612 : Family := [[2,6],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w2612 : Wins g2612 := branching (S:=[g75,g217,g214,g379,g2611]) (c:=[0,0,6,0,268,0,2,0,268,268,0,268,528,784,784,0,1036]) (by decide +kernel) (push w75 (push w217 (push w214 (push w379 (push w2611 emptyBook)))))
def g2613 : Family := [[3,9],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w2613 : Wins g2613 := branching (S:=[g25,g15,g45,g1717,g64,g68,g72,g76]) (c:=[0,0,0,9,265,0,0,0,521,771,0,9,1033,1289,1545,0,1801]) (by decide +kernel) (push w25 (push w15 (push w45 (push w1717 (push w64 (push w68 (push w72 (push w76 emptyBook))))))))
def g2614 : Family := [[0,2,6],[11,12],[4,8,12,16],[13,14,16]]
theorem w2614 : Wins g2614 := branching (S:=[g217,g1362,g1691,g1771,g2532,g2536,g2607,g1963]) (c:=[12,0,268,0,524,0,780,0,524,0,0,524,1035,1292,1548,0,1804]) (by decide +kernel) (push w217 (push w1362 (push w1691 (push w1771 (push w2532 (push w2536 (push w2607 (push w1963 emptyBook))))))))
def g2615 : Family := [[3,6,9],[9,11,12],[4,8,12],[13,14]]
theorem w2615 : Wins g2615 := branching (S:=[g76,g1270,g1414,g417,g2601]) (c:=[0,0,0,9,268,0,9,0,268,524,0,9,777,1038,1037,0,0]) (by decide +kernel) (push w76 (push w1270 (push w1414 (push w417 (push w2601 emptyBook)))))
def g2616 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[4,8,12,16],[13,14,16]]
theorem w2616 : Wins g2616 := branching (S:=[g2612,g1376,g1718,g1836,g2613,g2578,g2614,g2589,g2594,g2600,g2615]) (c:=[3,0,256,512,768,0,1024,0,1280,1539,0,1801,2057,2320,2320,0,2560]) (by decide +kernel) (push w2612 (push w1376 (push w1718 (push w1836 (push w2613 (push w2578 (push w2614 (push w2589 (push w2594 (push w2600 (push w2615 emptyBook)))))))))))
def g2617 : Family := [[2,6],[9,11,12],[4,8,12],[13,14,15]]
theorem w2617 : Wins g2617 := branching (S:=[g1304,g218,g410,g380,g2604,g2611]) (c:=[0,0,6,0,268,0,2,0,268,268,0,268,514,780,1036,1292,0]) (by decide +kernel) (push w1304 (push w218 (push w410 (push w380 (push w2604 (push w2611 emptyBook))))))
def g2618 : Family := [[11,12],[4,8,12],[13,14,15]]
theorem w2618 : Wins g2618 := branching (S:=[g0,g65,g10,g12,g14]) (c:=[0,0,0,0,12,0,0,0,12,0,0,12,267,524,780,1036,0]) (by decide +kernel) (push w0 (push w65 (push w10 (push w12 (push w14 emptyBook)))))
def g2619 : Family := [[6,9],[9,11,12],[4,8,12],[13,14,15]]
theorem w2619 : Wins g2619 := branching (S:=[g16,g26,g46,g2618,g65,g69,g73,g76]) (c:=[0,0,0,0,9,0,265,0,521,774,0,265,1033,1289,1545,1801,0]) (by decide +kernel) (push w16 (push w26 (push w46 (push w2618 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g2620 : Family := [[3,9],[9,11,12],[4,8,12],[13,14,15]]
theorem w2620 : Wins g2620 := branching (S:=[g26,g16,g46,g2618,g65,g69,g73,g76]) (c:=[0,0,0,9,265,0,0,0,521,771,0,9,1033,1289,1545,1801,0]) (by decide +kernel) (push w26 (push w16 (push w46 (push w2618 (push w65 (push w69 (push w73 (push w76 emptyBook))))))))
def g2621 : Family := [[0,2,6],[11,12],[4,8,12],[13,14,15]]
theorem w2621 : Wins g2621 := branching (S:=[g218,g1364,g1680,g1487,g2533,g1957,g1960,g1963]) (c:=[12,0,268,0,524,0,780,0,524,0,0,524,1035,1292,1548,1804,0]) (by decide +kernel) (push w218 (push w1364 (push w1680 (push w1487 (push w2533 (push w1957 (push w1960 (push w1963 emptyBook))))))))
def g2622 : Family := [[0,3,8],[3,6,9],[0,2,6],[9,11,12],[4,8,12],[13,14,15]]
theorem w2622 : Wins g2622 := branching (S:=[g2617,g1377,g2619,g1837,g2620,g2579,g2621,g2590,g2596,g2602,g2609,g2615]) (c:=[3,0,256,512,776,0,1024,0,1280,1539,0,1801,2056,2304,2560,2816,0]) (by decide +kernel) (push w2617 (push w1377 (push w2619 (push w1837 (push w2620 (push w2579 (push w2621 (push w2590 (push w2596 (push w2602 (push w2609 (push w2615 emptyBook))))))))))))
def g2623 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6],[2,7,12],[9,11,12],[4,7,13],[3,7,11,15],[4,8,12,16],[13,14,15,16]]
theorem w2623 : Wins g2623 := branching (S:=[g401,g1378,g1668,g1838,g1949,g2044,g2121,g2580,g2541,g2591,g2597,g2603,g2610,g2616,g2622]) (c:=[3,0,263,518,775,1031,1283,1548,1799,2051,0,2311,2567,2823,3079,3335,3591]) (by decide +kernel) (push w401 (push w1378 (push w1668 (push w1838 (push w1949 (push w2044 (push w2121 (push w2580 (push w2541 (push w2591 (push w2597 (push w2603 (push w2610 (push w2616 (push w2622 emptyBook)))))))))))))))
def g2624 : Family := [[0,2,6,10],[9,10],[13,14,15]]
theorem w2624 : Wins g2624 := branching (S:=[g0,g1680,g10,g12,g14]) (c:=[10,0,10,0,0,0,10,0,0,10,265,0,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w1680 (push w10 (push w12 (push w14 emptyBook)))))
def g2625 : Family := [[0,2,6,10],[9,10],[4,16],[13,14,15,16]]
theorem w2625 : Wins g2625 := branching (S:=[g42,g1805,g2520,g2624]) (c:=[10,0,10,0,272,0,10,0,0,10,521,0,0,272,272,272,772]) (by decide +kernel) (push w42 (push w1805 (push w2520 (push w2624 emptyBook))))
def g2626 : Family := [[0,2,6,10],[9,10,12],[4,12,16],[14,15,16]]
theorem w2626 : Wins g2626 := branching (S:=[g43,g1436,g1684,g1805,g1842,g1672]) (c:=[10,0,10,0,268,0,10,0,0,268,524,0,784,0,1040,1040,1292]) (by decide +kernel) (push w43 (push w1436 (push w1684 (push w1805 (push w1842 (push w1672 emptyBook))))))
def g2627 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[9,10,12],[4,7,10,13],[4,12,16],[13,14,15,16]]
theorem w2627 : Wins g2627 := branching (S:=[g335,g2517,g1814,g1924,g2016,g2074,g2519,g2518,g2625,g2626,g2524,g2525,g2526]) (c:=[12,0,268,0,524,775,1031,1292,0,1548,1804,0,2055,2311,2572,2828,3084]) (by decide +kernel) (push w335 (push w2517 (push w1814 (push w1924 (push w2016 (push w2074 (push w2519 (push w2518 (push w2625 (push w2626 (push w2524 (push w2525 (push w2526 emptyBook)))))))))))))
def g2628 : Family := [[0,3],[0,2,6,10]]
theorem w2628 : Wins g2628 := branching (S:=[g187,[]]) (c:=[3,0,256,256,0,0,256,0,0,0,256,0,0,0,0,0,0]) (by decide +kernel) (push w187 (push noGoals emptyBook))
def g2629 : Family := [[0,3,8],[0,2,6,10]]
theorem w2629 : Wins g2629 := branching (S:=[g187,[]]) (c:=[3,0,256,256,0,0,256,0,256,0,256,0,0,0,0,0,0]) (by decide +kernel) (push w187 (push noGoals emptyBook))
def g2630 : Family := [[0,3,8],[0,2,6,10],[4,8,16],[14,15,16]]
theorem w2630 : Wins g2630 := branching (S:=[g203,g62,g1436,g2628,g2629,g1672]) (c:=[8,0,256,520,520,0,256,0,784,0,256,0,0,0,1040,1040,1288]) (by decide +kernel) (push w203 (push w62 (push w1436 (push w2628 (push w2629 (push w1672 emptyBook))))))
def g2631 : Family := [[0,3,8],[0,2,6,10],[4,8,16],[13,15,16]]
theorem w2631 : Wins g2631 := branching (S:=[g1674,g63,g1437,g2628,g2629,g1675]) (c:=[8,0,256,520,520,0,256,0,784,0,256,0,0,1040,0,1040,1288]) (by decide +kernel) (push w1674 (push w63 (push w1437 (push w2628 (push w2629 (push w1675 emptyBook))))))
def g2632 : Family := [[0,3,8],[0,2,6,10],[4,8,16],[13,14,16]]
theorem w2632 : Wins g2632 := branching (S:=[g1677,g64,g1438,g2628,g2629,g1678]) (c:=[8,0,256,520,520,0,256,0,784,0,256,0,0,1040,1040,0,1288]) (by decide +kernel) (push w1677 (push w64 (push w1438 (push w2628 (push w2629 (push w1678 emptyBook))))))
def g2633 : Family := [[3,6,9],[0,2,6,10],[9,10],[13,14,15]]
theorem w2633 : Wins g2633 := branching (S:=[g188,g1257,g1439,g1425,g1293,g1680,g1672,g1675,g1678]) (c:=[9,0,265,521,0,0,777,0,0,1034,1289,0,0,1545,1801,2057,0]) (by decide +kernel) (push w188 (push w1257 (push w1439 (push w1425 (push w1293 (push w1680 (push w1672 (push w1675 (push w1678 emptyBook)))))))))
def g2634 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10],[4,8,16],[13,14,15,16]]
theorem w2634 : Wins g2634 := branching (S:=[g412,g1384,g1670,g1841,g2053,g2625,g2549,g1948,g2630,g2631,g2632,g2633]) (c:=[3,0,265,521,776,0,1033,0,1283,1546,1801,0,0,2057,2313,2569,2824]) (by decide +kernel) (push w412 (push w1384 (push w1670 (push w1841 (push w2053 (push w2625 (push w2549 (push w1948 (push w2630 (push w2631 (push w2632 (push w2633 emptyBook))))))))))))
def g2635 : Family := [[2,6,10],[9,10,12],[4,8,12,16],[14,15,16]]
theorem w2635 : Wins g2635 := branching (S:=[g23,g11,g43,g215,g62,g426,g69]) (c:=[0,0,10,0,266,0,10,0,522,10,780,0,1034,0,1296,1296,1546]) (by decide +kernel) (push w23 (push w11 (push w43 (push w215 (push w62 (push w426 (push w69 emptyBook)))))))
def g2636 : Family := [[0,2,6,10],[10,12],[4,8,12,16],[14,15,16]]
theorem w2636 : Wins g2636 := branching (S:=[g23,g1436,g1684,g62,g67,g68,g1672]) (c:=[10,0,10,0,268,0,10,0,268,0,524,0,778,0,1034,1290,1548]) (by decide +kernel) (push w23 (push w1436 (push w1684 (push w62 (push w67 (push w68 (push w1672 emptyBook)))))))
def g2637 : Family := [[0,8],[0,2,6,10]]
theorem w2637 : Wins g2637 := branching (S:=[g187,[]]) (c:=[8,0,256,0,0,0,256,0,256,0,256,0,0,0,0,0,0]) (by decide +kernel) (push w187 (push noGoals emptyBook))
def g2638 : Family := [[0,2,6,10],[10,12]]
theorem w2638 : Wins g2638 := branching (S:=[[],g1671]) (c:=[10,0,10,0,0,0,10,0,0,0,268,0,10,0,0,0,0]) (by decide +kernel) (push noGoals (push w1671 emptyBook))
def g2639 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12]]
theorem w2639 : Wins g2639 := branching (S:=[g426,g1385,g2637,g2046,g1842,g2638,g2586,g2629]) (c:=[3,0,256,521,0,0,771,0,1027,1283,1545,0,1801,0,0,0,0]) (by decide +kernel) (push w426 (push w1385 (push w2637 (push w2046 (push w1842 (push w2638 (push w2586 (push w2629 emptyBook))))))))
def g2640 : Family := [[0,2,6,10],[9,10,12],[4,8,12]]
theorem w2640 : Wins g2640 := branching (S:=[g22,g1434,g1671,g240]) (c:=[10,0,10,0,268,0,10,0,268,268,524,0,778,0,0,0,0]) (by decide +kernel) (push w22 (push w1434 (push w1671 (push w240 emptyBook))))
def g2641 : Family := [[0,2,6,10],[9,10,12],[4,8,12],[14,15]]
theorem w2641 : Wins g2641 := branching (S:=[g69,g1672,g1957,g413,g2640]) (c:=[10,0,10,0,268,0,10,0,268,268,524,0,778,0,1039,1038,0]) (by decide +kernel) (push w69 (push w1672 (push w1957 (push w413 (push w2640 emptyBook)))))
def g2642 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[4,8,12,16],[14,15,16]]
theorem w2642 : Wins g2642 := branching (S:=[g2635,g1386,g1673,g1843,g2047,g2626,g2636,g2587,g2630,g2639,g2641]) (c:=[3,0,256,521,771,0,1027,0,1283,1539,1801,0,2057,0,2320,2320,2563]) (by decide +kernel) (push w2635 (push w1386 (push w1673 (push w1843 (push w2047 (push w2626 (push w2636 (push w2587 (push w2630 (push w2639 (push w2641 emptyBook)))))))))))
def g2643 : Family := [[2,6,10],[9,10,12],[4,8,12,16],[13,15,16]]
theorem w2643 : Wins g2643 := branching (S:=[g24,g13,g44,g216,g63,g426,g73]) (c:=[0,0,10,0,266,0,10,0,522,10,780,0,1034,1296,0,1296,1546]) (by decide +kernel) (push w24 (push w13 (push w44 (push w216 (push w63 (push w426 (push w73 emptyBook)))))))
def g2644 : Family := [[0,2,6,10],[9,10,12],[4,12,16],[13,15,16]]
theorem w2644 : Wins g2644 := branching (S:=[g44,g1437,g1688,g1805,g1842,g1675]) (c:=[10,0,10,0,268,0,10,0,0,268,524,0,784,1040,0,1040,1292]) (by decide +kernel) (push w44 (push w1437 (push w1688 (push w1805 (push w1842 (push w1675 emptyBook))))))
def g2645 : Family := [[0,2,6,10],[10,12],[4,8,12,16],[13,15,16]]
theorem w2645 : Wins g2645 := branching (S:=[g24,g1437,g1688,g63,g67,g72,g1675]) (c:=[10,0,10,0,268,0,10,0,268,0,524,0,778,1034,0,1290,1548]) (by decide +kernel) (push w24 (push w1437 (push w1688 (push w63 (push w67 (push w72 (push w1675 emptyBook)))))))
def g2646 : Family := [[0,2,6,10],[9,10,12],[4,8,12],[13,15]]
theorem w2646 : Wins g2646 := branching (S:=[g73,g1675,g1960,g415,g2640]) (c:=[10,0,10,0,268,0,10,0,268,268,524,0,778,1039,0,1037,0]) (by decide +kernel) (push w73 (push w1675 (push w1960 (push w415 (push w2640 emptyBook)))))
def g2647 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[4,8,12,16],[13,15,16]]
theorem w2647 : Wins g2647 := branching (S:=[g2643,g1387,g1676,g1844,g2048,g2644,g2645,g2588,g2631,g2639,g2646]) (c:=[3,0,256,521,771,0,1027,0,1283,1539,1801,0,2057,2320,0,2320,2563]) (by decide +kernel) (push w2643 (push w1387 (push w1676 (push w1844 (push w2048 (push w2644 (push w2645 (push w2588 (push w2631 (push w2639 (push w2646 emptyBook)))))))))))
def g2648 : Family := [[2,6,10],[9,10,12],[4,8,12,16],[13,14,16]]
theorem w2648 : Wins g2648 := branching (S:=[g25,g15,g45,g217,g64,g426,g76]) (c:=[0,0,10,0,266,0,10,0,522,10,780,0,1034,1296,1296,0,1546]) (by decide +kernel) (push w25 (push w15 (push w45 (push w217 (push w64 (push w426 (push w76 emptyBook)))))))
def g2649 : Family := [[0,2,6,10],[9,10,12],[4,12,16],[13,14,16]]
theorem w2649 : Wins g2649 := branching (S:=[g45,g1438,g1691,g1805,g1842,g1678]) (c:=[10,0,10,0,268,0,10,0,0,268,524,0,784,1040,1040,0,1292]) (by decide +kernel) (push w45 (push w1438 (push w1691 (push w1805 (push w1842 (push w1678 emptyBook))))))
def g2650 : Family := [[0,2,6,10],[10,12],[4,8,12,16],[13,14,16]]
theorem w2650 : Wins g2650 := branching (S:=[g25,g1438,g1691,g64,g68,g72,g1678]) (c:=[10,0,10,0,268,0,10,0,268,0,524,0,778,1034,1290,0,1548]) (by decide +kernel) (push w25 (push w1438 (push w1691 (push w64 (push w68 (push w72 (push w1678 emptyBook)))))))
def g2651 : Family := [[0,2,6,10],[9,10,12],[4,8,12],[13,14]]
theorem w2651 : Wins g2651 := branching (S:=[g76,g1678,g1963,g417,g2640]) (c:=[10,0,10,0,268,0,10,0,268,268,524,0,778,1038,1037,0,0]) (by decide +kernel) (push w76 (push w1678 (push w1963 (push w417 (push w2640 emptyBook)))))
def g2652 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[4,8,12,16],[13,14,16]]
theorem w2652 : Wins g2652 := branching (S:=[g2648,g1388,g1679,g1845,g2049,g2649,g2650,g2589,g2632,g2639,g2651]) (c:=[3,0,256,521,771,0,1027,0,1283,1539,1801,0,2057,2320,2320,0,2563]) (by decide +kernel) (push w2648 (push w1388 (push w1679 (push w1845 (push w2049 (push w2649 (push w2650 (push w2589 (push w2632 (push w2639 (push w2651 emptyBook)))))))))))
def g2653 : Family := [[2,6,10],[9,10,12],[4,8,12],[13,14,15]]
theorem w2653 : Wins g2653 := branching (S:=[g26,g188,g218,g65,g69,g73,g76]) (c:=[0,0,10,0,268,0,10,0,268,10,524,0,778,1034,1290,1546,0]) (by decide +kernel) (push w26 (push w188 (push w218 (push w65 (push w69 (push w73 (push w76 emptyBook)))))))
def g2654 : Family := [[0,2,10],[9,10,12],[4,8,12],[13,14,15]]
theorem w2654 : Wins g2654 := branching (S:=[g26,g1425,g1487,g65,g69,g73,g76]) (c:=[10,0,10,0,268,0,0,0,268,10,524,0,778,1034,1290,1546,0]) (by decide +kernel) (push w26 (push w1425 (push w1487 (push w65 (push w69 (push w73 (push w76 emptyBook)))))))
def g2655 : Family := [[0,2,6,10],[9,10,12],[4,12],[13,14,15]]
theorem w2655 : Wins g2655 := branching (S:=[g188,g1257,g1439,g1425,g1680,g2624,g1672,g1675,g1678]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,0,1284,1548,1804,2060,0]) (by decide +kernel) (push w188 (push w1257 (push w1439 (push w1425 (push w1680 (push w2624 (push w1672 (push w1675 (push w1678 emptyBook)))))))))
def g2656 : Family := [[0,2,6,10],[10,12],[4,8,12],[13,14,15]]
theorem w2656 : Wins g2656 := branching (S:=[g26,g1439,g1680,g65,g1672,g1675,g1678]) (c:=[10,0,10,0,268,0,10,0,268,0,524,0,778,1036,1292,1548,0]) (by decide +kernel) (push w26 (push w1439 (push w1680 (push w65 (push w1672 (push w1675 (push w1678 emptyBook)))))))
def g2657 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,12],[4,8,12],[13,14,15]]
theorem w2657 : Wins g2657 := branching (S:=[g2653,g1389,g1681,g1846,g2654,g2655,g2656,g2590,g2633,g2641,g2646,g2651]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1801,0,2056,2307,2563,2819,0]) (by decide +kernel) (push w2653 (push w1389 (push w1681 (push w1846 (push w2654 (push w2655 (push w2656 (push w2590 (push w2633 (push w2641 (push w2646 (push w2651 emptyBook))))))))))))
def g2658 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,12],[4,7,10,13],[3,7,15],[4,8,12,16],[13,14,15,16]]
theorem w2658 : Wins g2658 := branching (S:=[g402,g1390,g1682,g1847,g1956,g2050,g2124,g2627,g2547,g2591,g2634,g2642,g2647,g2652,g2657]) (c:=[3,0,263,519,775,1031,1283,1539,1795,2051,2311,0,2567,2823,3079,3335,3591]) (by decide +kernel) (push w402 (push w1390 (push w1682 (push w1847 (push w1956 (push w2050 (push w2124 (push w2627 (push w2547 (push w2591 (push w2634 (push w2642 (push w2647 (push w2652 (push w2657 emptyBook)))))))))))))))
def g2659 : Family := [[0,2,6,10],[9,10,11],[4,16],[14,15,16]]
theorem w2659 : Wins g2659 := branching (S:=[g185,g1925,g1745,g1742,g1798,g1926,g1805,g1958]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,0,0,528,528,1796]) (by decide +kernel) (push w185 (push w1925 (push w1745 (push w1742 (push w1798 (push w1926 (push w1805 (push w1958 emptyBook))))))))
def g2660 : Family := [[0,2,6,10],[9,10,11],[4,16],[13,15,16]]
theorem w2660 : Wins g2660 := branching (S:=[g185,g1925,g1745,g1742,g1798,g1926,g1805,g1961]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,0,528,0,528,1796]) (by decide +kernel) (push w185 (push w1925 (push w1745 (push w1742 (push w1798 (push w1926 (push w1805 (push w1961 emptyBook))))))))
def g2661 : Family := [[0,2,6,10],[9,10,11],[4,16],[13,14,16]]
theorem w2661 : Wins g2661 := branching (S:=[g185,g1925,g1745,g1742,g1798,g1926,g1805,g1964]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,0,528,528,0,1796]) (by decide +kernel) (push w185 (push w1925 (push w1745 (push w1742 (push w1798 (push w1926 (push w1805 (push w1964 emptyBook))))))))
def g2662 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11],[13,14,15]]
theorem w2662 : Wins g2662 := branching (S:=[g220,g1336,g1601,g1765,g1820,g2574,g2624,g1958,g1961,g1964]) (c:=[3,0,256,512,0,0,771,0,0,1027,1280,1539,0,1795,2051,2307,0]) (by decide +kernel) (push w220 (push w1336 (push w1601 (push w1765 (push w1820 (push w2574 (push w2624 (push w1958 (push w1961 (push w1964 emptyBook))))))))))
def g2663 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11],[4,16],[13,14,15,16]]
theorem w2663 : Wins g2663 := branching (S:=[g337,g1337,g1602,g1807,g2017,g2521,g2575,g2625,g2659,g2660,g2661,g2662]) (c:=[3,0,256,512,784,0,1027,0,0,1283,1536,1795,0,2051,2307,2563,2820]) (by decide +kernel) (push w337 (push w1337 (push w1602 (push w1807 (push w2017 (push w2521 (push w2575 (push w2625 (push w2659 (push w2660 (push w2661 (push w2662 emptyBook))))))))))))
def g2664 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11]]
theorem w2664 : Wins g2664 := branching (S:=[g185,g1249,g2637,g1742,g1745,g1798,g2586,g2629]) (c:=[3,0,256,521,0,0,771,0,1027,1283,1545,1801,0,0,0,0,0]) (by decide +kernel) (push w185 (push w1249 (push w2637 (push w1742 (push w1745 (push w1798 (push w2586 (push w2629 emptyBook))))))))
def g2665 : Family := [[3,6,9],[0,2,6,10],[9,10,11]]
theorem w2665 : Wins g2665 := branching (S:=[g165,g1434,g1424,g452,g1671]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,0,0,0,0]) (by decide +kernel) (push w165 (push w1434 (push w1424 (push w452 (push w1671 emptyBook)))))
def g2666 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[14,15]]
theorem w2666 : Wins g2666 := branching (S:=[g420,g1672,g1488,g1081,g1957,g2665]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,0,1295,1294,0]) (by decide +kernel) (push w420 (push w1672 (push w1488 (push w1081 (push w1957 (push w2665 emptyBook))))))
def g2667 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[4,8,16],[14,15,16]]
theorem w2667 : Wins g2667 := branching (S:=[g414,g1393,g1687,g1848,g2054,g2659,g2550,g2592,g2630,g2664,g2666]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1801,2057,0,0,2320,2320,2568]) (by decide +kernel) (push w414 (push w1393 (push w1687 (push w1848 (push w2054 (push w2659 (push w2550 (push w2592 (push w2630 (push w2664 (push w2666 emptyBook)))))))))))
def g2668 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,15]]
theorem w2668 : Wins g2668 := branching (S:=[g421,g1675,g1714,g1082,g1960,g2665]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1295,0,1293,0]) (by decide +kernel) (push w421 (push w1675 (push w1714 (push w1082 (push w1960 (push w2665 emptyBook))))))
def g2669 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[4,8,16],[13,15,16]]
theorem w2669 : Wins g2669 := branching (S:=[g416,g1394,g1690,g1849,g2055,g2660,g2551,g2593,g2631,g2664,g2668]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1801,2057,0,2320,0,2320,2568]) (by decide +kernel) (push w416 (push w1394 (push w1690 (push w1849 (push w2055 (push w2660 (push w2551 (push w2593 (push w2631 (push w2664 (push w2668 emptyBook)))))))))))
def g2670 : Family := [[3,6,9],[0,2,6,10],[9,10,11],[13,14]]
theorem w2670 : Wins g2670 := branching (S:=[g422,g1678,g1491,g1083,g1963,g2665]) (c:=[6,0,6,265,0,0,521,0,0,774,1033,265,0,1294,1293,0,0]) (by decide +kernel) (push w422 (push w1678 (push w1491 (push w1083 (push w1963 (push w2665 emptyBook))))))
def g2671 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[4,8,16],[13,14,16]]
theorem w2671 : Wins g2671 := branching (S:=[g418,g1395,g1692,g1850,g2056,g2661,g2552,g2594,g2632,g2664,g2670]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1801,2057,0,2320,2320,0,2568]) (by decide +kernel) (push w418 (push w1395 (push w1692 (push w1850 (push w2056 (push w2661 (push w2552 (push w2594 (push w2632 (push w2664 (push w2670 emptyBook)))))))))))
def g2672 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11],[4,8],[13,14,15]]
theorem w2672 : Wins g2672 := branching (S:=[g423,g1396,g1693,g1851,g2057,g2662,g2553,g2596,g2633,g2666,g2668,g2670]) (c:=[8,0,264,520,776,0,1027,0,1284,1539,1800,2056,0,2312,2568,2824,0]) (by decide +kernel) (push w423 (push w1396 (push w1693 (push w1851 (push w2057 (push w2662 (push w2553 (push w2596 (push w2633 (push w2666 (push w2668 (push w2670 emptyBook))))))))))))
def g2673 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7],[9,10,11],[4,7,10,13],[3,7,11,15],[4,8,16],[13,14,15,16]]
theorem w2673 : Wins g2673 := branching (S:=[g424,g1397,g1694,g1852,g1966,g2058,g2164,g2663,g2554,g2597,g2634,g2667,g2669,g2671,g2672]) (c:=[7,0,263,519,775,1031,1287,1538,1799,2055,2311,2567,0,2823,3079,3335,3591]) (by decide +kernel) (push w424 (push w1397 (push w1694 (push w1852 (push w1966 (push w2058 (push w2164 (push w2663 (push w2554 (push w2597 (push w2634 (push w2667 (push w2669 (push w2671 (push w2672 emptyBook)))))))))))))))
def g2674 : Family := [[0,2,6],[9,11,12]]
theorem w2674 : Wins g2674 := branching (S:=[g56,g1671]) (c:=[2,0,0,0,0,0,0,0,0,267,0,265,265,0,0,0,0]) (by decide +kernel) (push w56 (push w1671 emptyBook))
def g2675 : Family := [[0,2,6,10],[9,10,11,12],[4,12]]
theorem w2675 : Wins g2675 := branching (S:=[g187,g1256,g1434,g1424,g1671,g1745]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,524,1284,0,0,0,0]) (by decide +kernel) (push w187 (push w1256 (push w1434 (push w1424 (push w1671 (push w1745 emptyBook))))))
def g2676 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[15,16]]
theorem w2676 : Wins g2676 := branching (S:=[g186,g1751,g1746,g1743,g1822,g2674,g1842,g1745,g2675]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,1808,0,0,528,2063]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1822 (push w2674 (push w1842 (push w1745 (push w2675 emptyBook)))))))))
def g2677 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[14,16]]
theorem w2677 : Wins g2677 := branching (S:=[g186,g1751,g1746,g1743,g1822,g2674,g1842,g1745,g2675]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,1808,0,528,0,2062]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1822 (push w2674 (push w1842 (push w1745 (push w2675 emptyBook)))))))))
def g2678 : Family := [[0,6,10],[14,15]]
theorem w2678 : Wins g2678 := branching (S:=[g10,g1256]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w1256 emptyBook))
def g2679 : Family := [[0,2,6,10],[9,10,11,12],[4,12],[14,15]]
theorem w2679 : Wins g2679 := branching (S:=[g222,g2678,g1672,g1488,g1957,g1958,g2675]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,524,1284,0,1551,1550,0]) (by decide +kernel) (push w222 (push w2678 (push w1672 (push w1488 (push w1957 (push w1958 (push w2675 emptyBook)))))))
def g2680 : Family := [[0,3],[3,6,9],[0,2,6,10],[9,10,11,12],[4,12,16],[14,15,16]]
theorem w2680 : Wins g2680 := branching (S:=[g338,g1338,g1604,g1808,g2018,g2522,g2576,g2626,g2659,g2676,g2677,g2679]) (c:=[3,0,256,512,771,0,1027,0,0,1283,1536,1795,2051,0,2307,2563,2819]) (by decide +kernel) (push w338 (push w1338 (push w1604 (push w1808 (push w2018 (push w2522 (push w2576 (push w2626 (push w2659 (push w2676 (push w2677 (push w2679 emptyBook))))))))))))
def g2681 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12]]
theorem w2681 : Wins g2681 := branching (S:=[g241,g1287,g1705,g1755,g1887,g2675,g2555,g2601,g2640,g2665]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1792,2051,2312,0,0,0,0]) (by decide +kernel) (push w241 (push w1287 (push w1705 (push w1755 (push w1887 (push w2675 (push w2555 (push w2601 (push w2640 (push w2665 emptyBook))))))))))
def g2682 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[15,16]]
theorem w2682 : Wins g2682 := branching (S:=[g427,g1403,g1701,g1853,g2061,g2676,g2556,g2600,g2639,g2664,g2681]) (c:=[3,0,272,512,784,0,1027,0,1283,1539,1808,2064,2320,0,0,784,2575]) (by decide +kernel) (push w427 (push w1403 (push w1701 (push w1853 (push w2061 (push w2676 (push w2556 (push w2600 (push w2639 (push w2664 (push w2681 emptyBook)))))))))))
def g2683 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[14,16]]
theorem w2683 : Wins g2683 := branching (S:=[g428,g1403,g1704,g1853,g2062,g2677,g2557,g2600,g2639,g2664,g2681]) (c:=[3,0,272,512,784,0,1027,0,1283,1539,1808,2064,2320,0,784,0,2574]) (by decide +kernel) (push w428 (push w1403 (push w1704 (push w1853 (push w2062 (push w2677 (push w2557 (push w2600 (push w2639 (push w2664 (push w2681 emptyBook)))))))))))
def g2684 : Family := [[0,2,6,10],[10,11,12],[4,8,12],[14,15]]
theorem w2684 : Wins g2684 := branching (S:=[g69,g1672,g1957,g413,g2555]) (c:=[10,0,10,0,268,0,10,0,268,0,524,268,778,0,1039,1038,0]) (by decide +kernel) (push w69 (push w1672 (push w1957 (push w413 (push w2555 emptyBook)))))
def g2685 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12],[14,15]]
theorem w2685 : Wins g2685 := branching (S:=[g429,g1405,g1706,g1854,g2063,g2679,g2684,g2602,g2641,g2666,g2681]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1792,2051,2312,0,2575,2574,0]) (by decide +kernel) (push w429 (push w1405 (push w1706 (push w1854 (push w2063 (push w2679 (push w2684 (push w2602 (push w2641 (push w2666 (push w2681 emptyBook)))))))))))
def g2686 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10],[3,7,11,15],[4,8,12,16],[14,15,16]]
theorem w2686 : Wins g2686 := branching (S:=[g430,g1406,g1707,g1855,g1970,g2064,g2183,g2680,g2559,g2603,g2642,g2667,g2682,g2683,g2685]) (c:=[3,0,263,519,775,1031,1287,1539,1799,2051,2311,2567,2823,0,3079,3335,3591]) (by decide +kernel) (push w430 (push w1406 (push w1707 (push w1855 (push w1970 (push w2064 (push w2183 (push w2680 (push w2559 (push w2603 (push w2642 (push w2667 (push w2682 (push w2683 (push w2685 emptyBook)))))))))))))))
def g2687 : Family := [[0,6,10],[13,15]]
theorem w2687 : Wins g2687 := branching (S:=[g12,g1256]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w1256 emptyBook))
def g2688 : Family := [[0,6,10],[9,10,11,12],[4,12,16],[13,15,16]]
theorem w2688 : Wins g2688 := branching (S:=[g44,g1751,g1360,g1925,g2687]) (c:=[10,0,0,0,272,0,10,0,0,10,524,10,784,272,0,272,1036]) (by decide +kernel) (push w44 (push w1751 (push w1360 (push w1925 (push w2687 emptyBook)))))
def g2689 : Family := [[5,6,7],[0,2,6,10],[7,10,13],[13,15,16]]
theorem w2689 : Wins g2689 := branching (S:=[g204,g1437,g1444,g1785,g1688,g1685,g2523]) (c:=[6,0,6,0,0,263,519,781,0,0,1031,0,0,1287,0,1549,1549]) (by decide +kernel) (push w204 (push w1437 (push w1444 (push w1785 (push w1688 (push w1685 (push w2523 emptyBook)))))))
def g2690 : Family := [[0,2,6],[9,11,12],[4,12,16],[13,15,16]]
theorem w2690 : Wins g2690 := branching (S:=[g216,g1360,g1688,g1769,g1926,g2674,g1960]) (c:=[12,0,268,0,524,0,780,0,0,524,0,524,1040,1296,0,1296,1548]) (by decide +kernel) (push w216 (push w1360 (push w1688 (push w1769 (push w1926 (push w2674 (push w1960 emptyBook)))))))
def g2691 : Family := [[9,10,11,12],[4,10,13]]
theorem w2691 : Wins g2691 := branching (S:=[[],g56]) (c:=[0,0,0,0,10,0,0,0,0,10,260,10,10,10,0,0,0]) (by decide +kernel) (push noGoals (push w56 emptyBook))
def g2692 : Family := [[5,6],[9,11,12]]
theorem w2692 : Wins g2692 := branching (S:=[g56,g128,g252,g4]) (c:=[0,0,0,0,0,6,5,0,0,261,0,517,773,0,0,0,0]) (by decide +kernel) (push w56 (push w128 (push w252 (push w4 emptyBook))))
def g2693 : Family := [[5,6],[9,10,11,12],[4,10,13]]
theorem w2693 : Wins g2693 := branching (S:=[g195,g2691,g2692]) (c:=[0,0,0,0,10,262,261,0,0,10,516,10,10,10,0,0,0]) (by decide +kernel) (push w195 (push w2691 (push w2692 emptyBook)))
def g2694 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13]]
theorem w2694 : Wins g2694 := branching (S:=[g186,g1751,g1746,g1743,g2693,g1822,g2674,g1842,g1745]) (c:=[7,0,263,0,519,519,775,1026,0,1287,1543,1799,2055,519,0,0,0]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w2693 (push w1822 (push w2674 (push w1842 (push w1745 emptyBook)))))))))
def g2695 : Family := [[5,6,7],[0,6,10]]
theorem w2695 : Wins g2695 := branching (S:=[[],g276]) (c:=[6,0,0,0,0,6,256,6,0,0,6,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w276 emptyBook))
def g2696 : Family := [[5,6,7],[0,2,6]]
theorem w2696 : Wins g2696 := branching (S:=[[],g276]) (c:=[6,0,6,0,0,6,256,6,0,0,0,0,0,0,0,0,0]) (by decide +kernel) (push noGoals (push w276 emptyBook))
def g2697 : Family := [[5,6,7],[0,2,6,10],[4,7,10]]
theorem w2697 : Wins g2697 := branching (S:=[g78,g1434,g1424,g93,g1671]) (c:=[6,0,6,0,263,263,519,774,0,0,1031,0,0,0,0,0,0]) (by decide +kernel) (push w78 (push w1434 (push w1424 (push w93 (push w1671 emptyBook)))))
def g2698 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,15]]
theorem w2698 : Wins g2698 := branching (S:=[g343,g2695,g2523,g85,g1714,g1785,g2696,g2697]) (c:=[13,0,269,0,525,774,1031,1293,0,0,1549,0,0,1807,0,525,0]) (by decide +kernel) (push w343 (push w2695 (push w2523 (push w85 (push w1714 (push w1785 (push w2696 (push w2697 emptyBook))))))))
def g2699 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,12,16],[13,15,16]]
theorem w2699 : Wins g2699 := branching (S:=[g339,g2688,g2689,g1930,g2019,g2093,g2524,g2690,g2660,g2676,g2694,g2698]) (c:=[7,0,263,0,524,775,1031,1292,0,1548,1799,1548,2055,2311,0,2576,2828]) (by decide +kernel) (push w339 (push w2688 (push w2689 (push w1930 (push w2019 (push w2093 (push w2524 (push w2690 (push w2660 (push w2676 (push w2694 (push w2698 emptyBook))))))))))))
def g2700 : Family := [[2,6,10],[9,10,11,12],[4,8,12,16],[13,16]]
theorem w2700 : Wins g2700 := branching (S:=[g72,g186,g425,g379,g426,g185,g241]) (c:=[0,0,10,0,272,0,10,0,272,528,784,1040,1296,272,0,0,1549]) (by decide +kernel) (push w72 (push w186 (push w425 (push w379 (push w426 (push w185 (push w241 emptyBook)))))))
def g2701 : Family := [[0,2,6,10],[9,10,11,12],[4,12,16],[13,16]]
theorem w2701 : Wins g2701 := branching (S:=[g186,g1751,g1746,g1743,g1822,g2674,g1842,g1745,g2675]) (c:=[16,0,272,0,528,0,784,0,0,1040,1296,1552,1808,528,0,0,2061]) (by decide +kernel) (push w186 (push w1751 (push w1746 (push w1743 (push w1822 (push w2674 (push w1842 (push w1745 (push w2675 emptyBook)))))))))
def g2702 : Family := [[0,2,6,10],[10,11,12],[4,8,12,16],[13,16]]
theorem w2702 : Wins g2702 := branching (S:=[g425,g1358,g1822,g2026,g2607,g72,g1798,g2555]) (c:=[16,0,272,0,528,0,784,0,528,0,1036,1290,1552,528,0,0,1805]) (by decide +kernel) (push w425 (push w1358 (push w1822 (push w2026 (push w2607 (push w72 (push w1798 (push w2555 emptyBook))))))))
def g2703 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12,16],[13,16]]
theorem w2703 : Wins g2703 := branching (S:=[g2700,g1403,g1713,g1853,g2065,g2701,g2702,g2600,g2639,g2664,g2681]) (c:=[3,0,272,512,784,0,1027,0,1283,1539,1808,2064,2320,784,0,0,2573]) (by decide +kernel) (push w2700 (push w1403 (push w1713 (push w1853 (push w2065 (push w2701 (push w2702 (push w2600 (push w2639 (push w2664 (push w2681 emptyBook)))))))))))
def g2704 : Family := [[2,6,10],[9,10,11,12],[4,8,12],[13,15]]
theorem w2704 : Wins g2704 := branching (S:=[g73,g224,g2604,g415,g241]) (c:=[0,0,10,0,268,0,10,0,268,10,524,10,778,1039,0,1037,0]) (by decide +kernel) (push w73 (push w224 (push w2604 (push w415 (push w241 emptyBook)))))
def g2705 : Family := [[0,2,6,10],[9,10,11,12],[4,12],[13,15]]
theorem w2705 : Wins g2705 := branching (S:=[g224,g2687,g1675,g1714,g1960,g1961,g2675]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,524,1284,1551,0,1549,0]) (by decide +kernel) (push w224 (push w2687 (push w1675 (push w1714 (push w1960 (push w1961 (push w2675 emptyBook)))))))
def g2706 : Family := [[0,2,6,10],[10,11,12],[4,8,12],[13,15]]
theorem w2706 : Wins g2706 := branching (S:=[g73,g1675,g1960,g415,g2555]) (c:=[10,0,10,0,268,0,10,0,268,0,524,268,778,1039,0,1037,0]) (by decide +kernel) (push w73 (push w1675 (push w1960 (push w415 (push w2555 emptyBook)))))
def g2707 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12],[13,15]]
theorem w2707 : Wins g2707 := branching (S:=[g2704,g1410,g1715,g1857,g2066,g2705,g2706,g2609,g2646,g2668,g2681]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1792,2051,2312,2575,0,2573,0]) (by decide +kernel) (push w2704 (push w1410 (push w1715 (push w1857 (push w2066 (push w2705 (push w2706 (push w2609 (push w2646 (push w2668 (push w2681 emptyBook)))))))))))
def g2708 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12,16],[13,15,16]]
theorem w2708 : Wins g2708 := branching (S:=[g442,g1411,g1716,g1858,g1972,g2067,g2187,g2699,g2564,g2610,g2647,g2669,g2682,g2703,g2707]) (c:=[3,0,263,519,775,1031,1283,1539,1795,2051,2311,2567,2823,3079,0,3335,3591]) (by decide +kernel) (push w442 (push w1411 (push w1716 (push w1858 (push w1972 (push w2067 (push w2187 (push w2699 (push w2564 (push w2610 (push w2647 (push w2669 (push w2682 (push w2703 (push w2707 emptyBook)))))))))))))))
def g2709 : Family := [[0,6,10],[13,14]]
theorem w2709 : Wins g2709 := branching (S:=[g14,g1256]) (c:=[6,0,0,0,0,0,0,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w1256 emptyBook))
def g2710 : Family := [[0,6,10],[9,10,11,12],[4,12,16],[13,14,16]]
theorem w2710 : Wins g2710 := branching (S:=[g45,g1751,g1362,g1925,g2709]) (c:=[10,0,0,0,272,0,10,0,0,10,524,10,784,272,272,0,1036]) (by decide +kernel) (push w45 (push w1751 (push w1362 (push w1925 (push w2709 emptyBook)))))
def g2711 : Family := [[5,6,7],[0,2,6,10],[7,10,13],[13,14,16]]
theorem w2711 : Wins g2711 := branching (S:=[g205,g1438,g1446,g1785,g1691,g1686,g2523]) (c:=[6,0,6,0,0,263,519,781,0,0,1031,0,0,1287,1549,0,1549]) (by decide +kernel) (push w205 (push w1438 (push w1446 (push w1785 (push w1691 (push w1686 (push w2523 emptyBook)))))))
def g2712 : Family := [[0,2,6],[9,11,12],[4,12,16],[13,14,16]]
theorem w2712 : Wins g2712 := branching (S:=[g217,g1362,g1691,g1771,g1926,g2674,g1963]) (c:=[12,0,268,0,524,0,780,0,0,524,0,524,1040,1296,1296,0,1548]) (by decide +kernel) (push w217 (push w1362 (push w1691 (push w1771 (push w1926 (push w2674 (push w1963 emptyBook)))))))
def g2713 : Family := [[5,6,7],[0,2,6,10],[4,7,10,13],[13,14]]
theorem w2713 : Wins g2713 := branching (S:=[g343,g2695,g2523,g86,g1491,g1785,g2696,g2697]) (c:=[13,0,269,0,525,774,1031,1293,0,0,1549,0,0,1806,525,0,0]) (by decide +kernel) (push w343 (push w2695 (push w2523 (push w86 (push w1491 (push w1785 (push w2696 (push w2697 emptyBook))))))))
def g2714 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,12,16],[13,14,16]]
theorem w2714 : Wins g2714 := branching (S:=[g340,g2710,g2711,g1931,g2020,g2094,g2525,g2712,g2661,g2677,g2694,g2713]) (c:=[7,0,263,0,524,775,1031,1292,0,1548,1799,1548,2055,2311,2576,0,2828]) (by decide +kernel) (push w340 (push w2710 (push w2711 (push w1931 (push w2020 (push w2094 (push w2525 (push w2712 (push w2661 (push w2677 (push w2694 (push w2713 emptyBook))))))))))))
def g2715 : Family := [[2,6,10],[9,10,11,12],[4,8,12],[13,14]]
theorem w2715 : Wins g2715 := branching (S:=[g76,g226,g2611,g417,g241]) (c:=[0,0,10,0,268,0,10,0,268,10,524,10,778,1038,1037,0,0]) (by decide +kernel) (push w76 (push w226 (push w2611 (push w417 (push w241 emptyBook)))))
def g2716 : Family := [[0,2,6,10],[9,10,11,12],[4,12],[13,14]]
theorem w2716 : Wins g2716 := branching (S:=[g226,g2709,g1678,g1491,g1963,g1964,g2675]) (c:=[12,0,268,0,524,0,780,0,0,524,1036,524,1284,1550,1549,0,0]) (by decide +kernel) (push w226 (push w2709 (push w1678 (push w1491 (push w1963 (push w1964 (push w2675 emptyBook)))))))
def g2717 : Family := [[0,2,6,10],[10,11,12],[4,8,12],[13,14]]
theorem w2717 : Wins g2717 := branching (S:=[g76,g1678,g1963,g417,g2555]) (c:=[10,0,10,0,268,0,10,0,268,0,524,268,778,1038,1037,0,0]) (by decide +kernel) (push w76 (push w1678 (push w1963 (push w417 (push w2555 emptyBook)))))
def g2718 : Family := [[0,3,8],[3,6,9],[0,2,6,10],[9,10,11,12],[4,8,12],[13,14]]
theorem w2718 : Wins g2718 := branching (S:=[g2715,g1415,g1719,g1860,g2068,g2716,g2717,g2615,g2651,g2670,g2681]) (c:=[3,0,256,520,776,0,1027,0,1283,1539,1792,2051,2312,2574,2573,0,0]) (by decide +kernel) (push w2715 (push w1415 (push w1719 (push w1860 (push w2068 (push w2716 (push w2717 (push w2615 (push w2651 (push w2670 (push w2681 emptyBook)))))))))))
def g2719 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11],[4,8,12,16],[13,14,16]]
theorem w2719 : Wins g2719 := branching (S:=[g445,g1416,g1720,g1861,g1974,g2069,g2190,g2714,g2567,g2616,g2652,g2671,g2683,g2703,g2718]) (c:=[3,0,263,519,775,1031,1283,1539,1795,2051,2311,2567,2823,3079,3335,0,3591]) (by decide +kernel) (push w445 (push w1416 (push w1720 (push w1861 (push w1974 (push w2069 (push w2190 (push w2714 (push w2567 (push w2616 (push w2652 (push w2671 (push w2683 (push w2703 (push w2718 emptyBook)))))))))))))))
def g2720 : Family := [[5,6,7],[0,6,10],[4,7,10,13],[13,14,15]]
theorem w2720 : Wins g2720 := branching (S:=[g79,g206,g1272,g39,g60,g342,g2695]) (c:=[6,0,0,0,262,6,519,774,0,0,1030,0,0,1286,1549,1549,0]) (by decide +kernel) (push w79 (push w206 (push w1272 (push w39 (push w60 (push w342 (push w2695 emptyBook)))))))
def g2721 : Family := [[5,6,7],[0,2,6,10],[7,10,13],[13,14,15]]
theorem w2721 : Wins g2721 := branching (S:=[g206,g1439,g1425,g1785,g1680,g1672,g2523]) (c:=[6,0,6,0,0,263,519,781,0,0,1031,0,0,1287,1549,1549,0]) (by decide +kernel) (push w206 (push w1439 (push w1425 (push w1785 (push w1680 (push w1672 (push w2523 emptyBook)))))))
def g2722 : Family := [[5,6,7],[0,2,6],[4,7,13],[13,14,15]]
theorem w2722 : Wins g2722 := branching (S:=[g60,g1680,g1487,g328,g1957,g2696]) (c:=[6,0,6,0,263,6,519,774,0,0,0,0,0,1031,1293,1293,0]) (by decide +kernel) (push w60 (push w1680 (push w1487 (push w328 (push w1957 (push w2696 emptyBook))))))
def g2723 : Family := [[5,6,7],[9,10,11],[13,14,15]]
theorem w2723 : Wins g2723 := branching (S:=[g169,g368,g436]) (c:=[0,0,0,0,0,6,5,5,0,266,265,265,0,526,525,525,0]) (by decide +kernel) (push w169 (push w368 (push w436 emptyBook)))
def g2724 : Family := [[0,6,10],[9,10,11],[13,14,15]]
theorem w2724 : Wins g2724 := branching (S:=[g0,g54,g10,g12,g14]) (c:=[10,0,0,0,0,0,10,0,0,10,256,10,0,522,778,1034,0]) (by decide +kernel) (push w0 (push w54 (push w10 (push w12 (push w14 emptyBook)))))
def g2725 : Family := [[5,6,7],[14,15]]
theorem w2725 : Wins g2725 := branching (S:=[g10,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w83 emptyBook))
def g2726 : Family := [[5,6,7],[13,15]]
theorem w2726 : Wins g2726 := branching (S:=[g12,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w83 emptyBook))
def g2727 : Family := [[5,6,7],[13,14]]
theorem w2727 : Wins g2727 := branching (S:=[g14,g83]) (c:=[0,0,0,0,0,6,5,5,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w83 emptyBook))
def g2728 : Family := [[5,6,7],[9,11],[13,14,15]]
theorem w2728 : Wins g2728 := branching (S:=[g54,g368,g2725,g2726,g2727]) (c:=[0,0,0,0,0,6,5,5,0,267,0,265,0,521,777,1033,0]) (by decide +kernel) (push w54 (push w368 (push w2725 (push w2726 (push w2727 emptyBook)))))
def g2729 : Family := [[5,6,7],[0,2,6,10],[2,7],[9,10,11],[13,14,15]]
theorem w2729 : Wins g2729 := branching (S:=[g2723,g2724,g1927,g1765,g2088,g1820,g2728,g2624,g1958,g1961,g1964]) (c:=[2,0,263,0,0,519,775,1026,0,1287,1538,1799,0,2055,2311,2567,0]) (by decide +kernel) (push w2723 (push w2724 (push w1927 (push w1765 (push w2088 (push w1820 (push w2728 (push w2624 (push w1958 (push w1961 (push w1964 emptyBook)))))))))))
def g2730 : Family := [[5,6,7],[0,2,6,10],[4,7,10],[14,15]]
theorem w2730 : Wins g2730 := branching (S:=[g342,g1672,g1488,g842,g1957,g2697]) (c:=[6,0,6,0,263,263,519,774,0,0,1031,0,0,0,1295,1294,0]) (by decide +kernel) (push w342 (push w1672 (push w1488 (push w842 (push w1957 (push w2697 emptyBook))))))
def g2731 : Family := [[5,6,7],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[4,12],[13,14,15]]
theorem w2731 : Wins g2731 := branching (S:=[g344,g2720,g2721,g1932,g2021,g2095,g2526,g2722,g2729,g2730,g2698,g2713]) (c:=[12,0,268,0,524,775,1031,1292,0,1548,1804,1548,2052,2316,2572,2828,0]) (by decide +kernel) (push w344 (push w2720 (push w2721 (push w1932 (push w2021 (push w2095 (push w2526 (push w2722 (push w2729 (push w2730 (push w2698 (push w2713 emptyBook))))))))))))
def g2732 : Family := [[0,3,8],[5,6,7,8],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[4,8,12],[13,14,15]]
theorem w2732 : Wins g2732 := branching (S:=[g447,g1421,g1739,g1881,g1976,g2071,g2193,g2731,g2569,g2622,g2657,g2672,g2685,g2707,g2718]) (c:=[3,0,263,520,776,1031,1283,1548,1795,2051,2311,2567,2823,3079,3335,3591,0]) (by decide +kernel) (push w447 (push w1421 (push w1739 (push w1881 (push w1976 (push w2071 (push w2193 (push w2731 (push w2569 (push w2622 (push w2657 (push w2672 (push w2685 (push w2707 (push w2718 emptyBook)))))))))))))))
def g2733 : Family := [[0,1],[1,2,3,4],[0,3,8],[5,6,7,8],[1,5,9],[3,6,9],[0,2,6,10],[2,7,12],[9,10,11,12],[4,7,10,13],[3,7,11,15],[1,6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w2733 : Wins g2733 := branching (S:=[g448,g1215,g1422,g1740,g1882,g1977,g2072,g2194,g2516,g2570,g2623,g2658,g2673,g2686,g2708,g2719,g2732]) (c:=[1,256,513,769,1025,1281,1537,1793,2048,2305,2561,2817,3073,3329,3585,3841,4097]) (by decide +kernel) (push w448 (push w1215 (push w1422 (push w1740 (push w1882 (push w1977 (push w2072 (push w2194 (push w2516 (push w2570 (push w2623 (push w2658 (push w2673 (push w2686 (push w2708 (push w2719 (push w2732 emptyBook)))))))))))))))))

def counterTable := g2733
theorem response : Wins counterTable := w2733
#print axioms response
end StripBook.Higher.Jagged.Sharp
