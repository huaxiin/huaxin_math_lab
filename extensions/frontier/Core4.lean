import Mate
set_option maxHeartbeats 4000000
namespace Outside.Core4
def q0 : Goals := [34,7,32801]
def p0 : List Goals := []
def t0 : List Entry := [(0,1,.pairs [(5,15)]),
  (1,5,.pairs [(0,2)]),
  (2,1,.pairs [(0,5)]),
  (5,1,.pairs [(0,15)]),
  (15,5,.pairs [(0,1)])]
theorem good0 : Safe q0 := by
  have u : known p0 := by
    unfold p0
    exact emptyKnown
  exact proved (n:=16) (T:=t0) u (by decide +kernel)
def q1 : Goals := [514,14,584]
def p1 : List Goals := []
def t1 : List Entry := [(1,9,.pairs [(2,3)]),
  (2,1,.pairs [(3,6)]),
  (3,1,.pairs [(6,9)]),
  (6,9,.pairs [(1,2)]),
  (9,1,.pairs [(3,6)])]
theorem good1 : Safe q1 := by
  have u : known p1 := by
    unfold p1
    exact emptyKnown
  exact proved (n:=10) (T:=t1) u (by decide +kernel)
def q2 : Goals := [11,224,546,584]
def p2 : List Goals := []
def t2 : List Entry := [(0,1,.pairs [(5,6),(3,9)]),
  (1,3,.pairs [(5,9),(6,7)]),
  (3,1,.pairs [(6,9),(5,7)]),
  (5,1,.pairs [(6,7),(3,9)]),
  (6,3,.pairs [(5,7),(1,9)]),
  (7,5,.pairs [(0,1),(3,6)]),
  (9,1,.pairs [(3,6),(5,7)])]
theorem good2 : Safe q2 := by
  have u : known p2 := by
    unfold p2
    exact emptyKnown
  exact proved (n:=10) (T:=t2) u (by decide +kernel)
def q3 : Goals := [14,224,546,584]
def p3 : List Goals := []
def t3 : List Entry := [(1,3,.pairs [(5,9),(6,7)]),
  (2,1,.pairs [(5,6),(3,9)]),
  (3,1,.pairs [(6,9),(5,7)]),
  (5,1,.pairs [(6,7),(3,9)]),
  (6,3,.pairs [(5,7),(1,9)]),
  (7,5,.pairs [(1,2),(3,6)]),
  (9,1,.pairs [(3,6),(5,7)])]
theorem good3 : Safe q3 := by
  have u : known p3 := by
    unfold p3
    exact emptyKnown
  exact proved (n:=10) (T:=t3) u (by decide +kernel)
def q4 : Goals := [33,546,584,15]
def p4 : List Goals := []
def t4 : List Entry := [(0,5,.pairs [(1,2),(3,6)]),
  (1,5,.pairs [(0,2),(3,6)]),
  (2,0,.pairs [(1,5),(3,6)]),
  (3,0,.pairs [(6,9),(1,5)]),
  (5,0,.pairs [(1,9),(3,6)]),
  (6,9,.pairs [(0,5),(1,2)]),
  (9,5,.pairs [(3,6),(0,1)])]
theorem good4 : Safe q4 := by
  have u : known p4 := by
    unfold p4
    exact emptyKnown
  exact proved (n:=10) (T:=t4) u (by decide +kernel)
def q5 : Goals := [34,72,32801,15]
def p5 : List Goals := [q0]
def t5 : List Entry := [(0,5,.pairs [(3,6),(1,2)]),
  (1,5,.pairs [(3,6),(0,2)]),
  (2,1,.pairs [(3,6),(0,5)]),
  (3,6,.ref 0),
  (5,1,.pairs [(3,6),(0,15)]),
  (6,3,.pairs [(1,5),(0,15)]),
  (15,5,.pairs [(3,6),(0,1)])]
theorem good5 : Safe q5 := by
  have u : known p5 := by
    unfold p5
    apply knows good0
    exact emptyKnown
  exact proved (n:=16) (T:=t5) u (by decide +kernel)
def q6 : Goals := [34,2304,7,32801]
def p6 : List Goals := [q0]
def t6 : List Entry := [(0,1,.pairs [(8,11),(5,15)]),
  (1,5,.pairs [(0,2),(8,11)]),
  (2,1,.pairs [(8,11),(0,5)]),
  (5,1,.pairs [(8,11),(0,15)]),
  (8,11,.ref 0),
  (11,8,.ref 0),
  (15,5,.pairs [(8,11),(0,1)])]
theorem good6 : Safe q6 := by
  have u : known p6 := by
    unfold p6
    apply knows good0
    exact emptyKnown
  exact proved (n:=16) (T:=t6) u (by decide +kernel)
def q7 : Goals := [80,4168,4368,53248]
def p7 : List Goals := []
def t7 : List Entry := [(3,12,.pairs [(4,6)]),
  (4,6,.pairs [(8,12),(14,15)]),
  (6,4,.pairs [(3,12),(14,15)]),
  (8,12,.pairs [(4,6)]),
  (12,4,.pairs [(3,6),(14,15)]),
  (14,12,.pairs [(4,6)]),
  (15,12,.pairs [(4,6)])]
theorem good7 : Safe q7 := by
  have u : known p7 := by
    unfold p7
    exact emptyKnown
  exact proved (n:=16) (T:=t7) u (by decide +kernel)
def q8 : Goals := [96,546,584,15]
def p8 : List Goals := []
def t8 : List Entry := [(0,1,.pairs [(5,6),(3,9)]),
  (1,5,.pairs [(0,2),(3,6)]),
  (2,1,.pairs [(5,6),(3,9)]),
  (3,6,.pairs [(0,1),(5,9)]),
  (5,6,.pairs [(1,9),(0,2)]),
  (6,5,.pairs [(3,9),(0,1)]),
  (9,5,.pairs [(3,6),(0,1)])]
theorem good8 : Safe q8 := by
  have u : known p8 := by
    unfold p8
    exact emptyKnown
  exact proved (n:=10) (T:=t8) u (by decide +kernel)
def q9 : Goals := [514,14,584,2816]
def p9 : List Goals := []
def t9 : List Entry := [(1,9,.pairs [(2,3)]),
  (2,1,.pairs [(3,6),(8,9)]),
  (3,9,.pairs [(1,2)]),
  (6,9,.pairs [(1,2)]),
  (8,9,.pairs [(1,2)]),
  (9,1,.pairs [(3,6),(8,11)]),
  (11,9,.pairs [(1,2)])]
theorem good9 : Safe q9 := by
  have u : known p9 := by
    unfold p9
    exact emptyKnown
  exact proved (n:=12) (T:=t9) u (by decide +kernel)
def q10 : Goals := [514,1025,584,15]
def p10 : List Goals := [q1]
def t10 : List Entry := [(0,10,.ref 0),
  (1,9,.pairs [(0,10),(2,3)]),
  (2,0,.pairs [(1,9),(3,6)]),
  (3,9,.pairs [(0,10),(1,2)]),
  (6,9,.pairs [(0,10),(1,2)]),
  (9,1,.pairs [(3,6),(0,10)]),
  (10,0,.pairs [(1,9),(3,6)])]
theorem good10 : Safe q10 := by
  have u : known p10 := by
    unfold p10
    apply knows good1
    exact emptyKnown
  exact proved (n:=11) (T:=t10) u (by decide +kernel)
def q11 : Goals := [768,7,546,32801]
def p11 : List Goals := [q0]
def t11 : List Entry := [(0,1,.pairs [(8,9),(5,15)]),
  (1,9,.pairs [(0,2),(5,15)]),
  (2,0,.pairs [(8,9),(1,5)]),
  (5,9,.pairs [(0,15),(1,2)]),
  (8,9,.pairs [(0,1),(5,15)]),
  (9,8,.ref 0),
  (15,0,.pairs [(8,9),(1,5)])]
theorem good11 : Safe q11 := by
  have u : known p11 := by
    unfold p11
    apply knows good0
    exact emptyKnown
  exact proved (n:=16) (T:=t11) u (by decide +kernel)
def q12 : Goals := [768,208,4368,4680]
def p12 : List Goals := []
def t12 : List Entry := [(3,9,.pairs [(4,6),(8,12)]),
  (4,8,.pairs [(6,7),(3,9)]),
  (6,4,.pairs [(8,9),(3,12)]),
  (7,4,.pairs [(8,9),(3,6)]),
  (8,9,.pairs [(4,12),(6,7)]),
  (9,8,.pairs [(4,6),(3,12)]),
  (12,8,.pairs [(4,6),(3,9)])]
theorem good12 : Safe q12 := by
  have u : known p12 := by
    unfold p12
    exact emptyKnown
  exact proved (n:=13) (T:=t12) u (by decide +kernel)
def q13 : Goals := [34,72,2304,32801,15]
def p13 : List Goals := [q6,q5]
def t13 : List Entry := [(0,5,.pairs [(3,6),(1,2),(8,11)]),
  (1,5,.pairs [(3,6),(0,2),(8,11)]),
  (2,1,.pairs [(3,6),(8,11),(0,5)]),
  (3,6,.ref 0),
  (5,1,.pairs [(3,6),(8,11),(0,15)]),
  (6,3,.pairs [(1,5),(8,11),(0,15)]),
  (8,11,.ref 1),
  (11,8,.ref 1),
  (15,5,.pairs [(3,6),(8,11),(0,1)])]
theorem good13 : Safe q13 := by
  have u : known p13 := by
    unfold p13
    apply knows good6
    apply knows good5
    exact emptyKnown
  exact proved (n:=16) (T:=t13) u (by decide +kernel)
def q14 : Goals := [34,1152,7,3328,33825]
def p14 : List Goals := [q6]
def t14 : List Entry := [(0,1,.pairs [(7,10),(8,11),(5,15)]),
  (1,5,.pairs [(0,2),(7,10),(8,11)]),
  (2,1,.pairs [(7,10),(8,11),(0,5)]),
  (5,1,.pairs [(7,10),(8,11),(0,15)]),
  (7,10,.pairs [(1,5),(0,2)]),
  (8,10,.pairs [(1,5),(0,2)]),
  (10,7,.ref 0),
  (11,10,.pairs [(1,5),(0,2)]),
  (15,10,.pairs [(1,5),(0,2)])]
theorem good14 : Safe q14 := by
  have u : known p14 := by
    unfold p14
    apply knows good6
    exact emptyKnown
  exact proved (n:=16) (T:=t14) u (by decide +kernel)
def q15 : Goals := [272,11,546,584,240]
def p15 : List Goals := [q2]
def t15 : List Entry := [(0,1,.pairs [(4,8),(5,6),(3,9)]),
  (1,3,.pairs [(4,8),(5,9),(6,7)]),
  (3,1,.pairs [(4,8),(6,9),(5,7)]),
  (4,8,.ref 0),
  (5,1,.pairs [(4,8),(6,7),(3,9)]),
  (6,3,.pairs [(4,8),(5,7),(1,9)]),
  (7,4,.pairs [(0,1),(5,9),(3,6)]),
  (8,4,.pairs [(0,1),(5,9),(3,6)]),
  (9,1,.pairs [(3,6),(4,8),(5,7)])]
theorem good15 : Safe q15 := by
  have u : known p15 := by
    unfold p15
    apply knows good2
    exact emptyKnown
  exact proved (n:=10) (T:=t15) u (by decide +kernel)
def q16 : Goals := [272,14,546,584,240]
def p16 : List Goals := [q3]
def t16 : List Entry := [(1,3,.pairs [(4,8),(5,9),(6,7)]),
  (2,1,.pairs [(4,8),(5,6),(3,9)]),
  (3,1,.pairs [(4,8),(6,9),(5,7)]),
  (4,8,.ref 0),
  (5,1,.pairs [(4,8),(6,7),(3,9)]),
  (6,3,.pairs [(4,8),(5,7),(1,9)]),
  (7,4,.pairs [(1,2),(5,9),(3,6)]),
  (8,4,.pairs [(1,2),(5,9),(3,6)]),
  (9,1,.pairs [(3,6),(4,8),(5,7)])]
theorem good16 : Safe q16 := by
  have u : known p16 := by
    unfold p16
    apply knows good3
    exact emptyKnown
  exact proved (n:=10) (T:=t16) u (by decide +kernel)
def q17 : Goals := [272,112,546,584,15]
def p17 : List Goals := [q8]
def t17 : List Entry := [(0,1,.pairs [(4,8),(5,6),(3,9)]),
  (1,5,.pairs [(4,8),(0,2),(3,6)]),
  (2,1,.pairs [(4,8),(5,6),(3,9)]),
  (3,6,.pairs [(4,8),(0,1),(5,9)]),
  (4,8,.ref 0),
  (5,4,.pairs [(1,9),(3,6),(0,2)]),
  (6,4,.pairs [(3,9),(1,5),(0,2)]),
  (8,4,.pairs [(1,5),(0,2),(3,6)]),
  (9,5,.pairs [(3,6),(4,8),(0,1)])]
theorem good17 : Safe q17 := by
  have u : known p17 := by
    unfold p17
    apply knows good8
    exact emptyKnown
  exact proved (n:=10) (T:=t17) u (by decide +kernel)
def q18 : Goals := [514,14,1792,4368,4680]
def p18 : List Goals := []
def t18 : List Entry := [(1,9,.pairs [(2,3),(4,8)]),
  (2,1,.pairs [(8,9),(4,12),(3,6)]),
  (3,9,.pairs [(1,2),(4,8)]),
  (4,9,.pairs [(8,12),(1,2)]),
  (6,9,.pairs [(1,2),(4,8)]),
  (8,9,.pairs [(4,12),(1,2)]),
  (9,1,.pairs [(8,10),(4,12),(3,6)]),
  (10,9,.pairs [(1,2),(4,8)]),
  (12,9,.pairs [(4,8),(1,2)])]
theorem good18 : Safe q18 := by
  have u : known p18 := by
    unfold p18
    exact emptyKnown
  exact proved (n:=13) (T:=t18) u (by decide +kernel)
def q19 : Goals := [514,584,3584,33793,15]
def p19 : List Goals := []
def t19 : List Entry := [(0,9,.pairs [(10,15),(1,2)]),
  (1,9,.pairs [(0,2),(10,15)]),
  (2,9,.pairs [(0,1),(10,15)]),
  (3,9,.pairs [(0,1),(10,15)]),
  (6,9,.pairs [(0,10),(1,2)]),
  (9,1,.pairs [(3,6),(10,11),(0,15)]),
  (10,9,.pairs [(0,15),(1,2)]),
  (11,9,.pairs [(0,10),(1,2)]),
  (15,9,.pairs [(0,10),(1,2)])]
theorem good19 : Safe q19 := by
  have u : known p19 := by
    unfold p19
    exact emptyKnown
  exact proved (n:=16) (T:=t19) u (by decide +kernel)
def q20 : Goals := [514,32769,584,2816,15]
def p20 : List Goals := [q9]
def t20 : List Entry := [(0,15,.ref 0),
  (1,9,.pairs [(0,15),(2,3)]),
  (2,9,.pairs [(0,15),(1,3)]),
  (3,9,.pairs [(0,15),(1,2)]),
  (6,9,.pairs [(0,15),(1,2)]),
  (8,9,.pairs [(0,15),(1,2)]),
  (9,1,.pairs [(3,6),(8,11),(0,15)]),
  (11,9,.pairs [(0,15),(1,2)]),
  (15,0,.pairs [(1,9),(3,6),(8,11)])]
theorem good20 : Safe q20 := by
  have u : known p20 := by
    unfold p20
    apply knows good9
    exact emptyKnown
  exact proved (n:=16) (T:=t20) u (by decide +kernel)
def q21 : Goals := [514,49152,584,33793,15]
def p21 : List Goals := [q1,q10]
def t21 : List Entry := [(0,15,.ref 0),
  (1,9,.pairs [(14,15),(0,10),(2,3)]),
  (2,1,.pairs [(14,15),(0,10),(3,6)]),
  (3,9,.pairs [(14,15),(0,10),(1,2)]),
  (6,9,.pairs [(14,15),(0,10),(1,2)]),
  (9,1,.pairs [(3,6),(14,15),(0,10)]),
  (10,15,.pairs [(1,9),(3,6),(0,2)]),
  (14,15,.pairs [(1,9),(3,6),(0,2)]),
  (15,14,.ref 1)]
theorem good21 : Safe q21 := by
  have u : known p21 := by
    unfold p21
    apply knows good1
    apply knows good10
    exact emptyKnown
  exact proved (n:=16) (T:=t21) u (by decide +kernel)
def q22 : Goals := [520,546,2816,32801,15]
def p22 : List Goals := []
def t22 : List Entry := [(0,9,.pairs [(5,15),(1,2)]),
  (1,9,.pairs [(0,2),(5,15)]),
  (2,9,.pairs [(0,1),(5,15)]),
  (3,9,.pairs [(0,1),(5,15)]),
  (5,9,.pairs [(0,15),(1,2)]),
  (8,9,.pairs [(0,5),(1,2)]),
  (9,3,.pairs [(1,5),(8,11),(0,15)]),
  (11,9,.pairs [(0,5),(1,2)]),
  (15,9,.pairs [(0,5),(1,2)])]
theorem good22 : Safe q22 := by
  have u : known p22 := by
    unfold p22
    exact emptyKnown
  exact proved (n:=16) (T:=t22) u (by decide +kernel)
def q23 : Goals := [1152,224,546,584,15]
def p23 : List Goals := [q8]
def t23 : List Entry := [(0,1,.pairs [(7,10),(5,6),(3,9)]),
  (1,5,.pairs [(7,10),(0,2),(3,6)]),
  (2,1,.pairs [(7,10),(5,6),(3,9)]),
  (3,6,.pairs [(7,10),(0,1),(5,9)]),
  (5,7,.pairs [(1,9),(3,6),(0,2)]),
  (6,7,.pairs [(3,9),(1,5),(0,2)]),
  (7,10,.ref 0),
  (9,5,.pairs [(3,6),(7,10),(0,1)]),
  (10,7,.pairs [(1,5),(0,2),(3,6)])]
theorem good23 : Safe q23 := by
  have u : known p23 := by
    unfold p23
    apply knows good8
    exact emptyKnown
  exact proved (n:=11) (T:=t23) u (by decide +kernel)
def q24 : Goals := [1152,224,546,1057,15]
def p24 : List Goals := []
def t24 : List Entry := [(0,5,.pairs [(7,10),(1,2)]),
  (1,5,.pairs [(7,10),(0,2)]),
  (2,5,.pairs [(7,10),(0,1)]),
  (3,5,.pairs [(7,10),(0,1)]),
  (5,7,.pairs [(1,9),(0,10),(2,3)]),
  (6,5,.pairs [(7,10),(0,1)]),
  (7,10,.pairs [(5,6),(1,9),(0,2)]),
  (9,5,.pairs [(7,10),(0,1)]),
  (10,7,.pairs [(0,5),(1,9),(2,3)])]
theorem good24 : Safe q24 := by
  have u : known p24 := by
    unfold p24
    exact emptyKnown
  exact proved (n:=11) (T:=t24) u (by decide +kernel)
def q25 : Goals := [1152,546,584,1057,15]
def p25 : List Goals := [q4]
def t25 : List Entry := [(0,10,.pairs [(1,2),(5,9),(3,6)]),
  (1,5,.pairs [(7,10),(0,2),(3,6)]),
  (2,0,.pairs [(7,10),(1,5),(3,6)]),
  (3,9,.pairs [(7,10),(0,5),(1,2)]),
  (5,10,.pairs [(1,9),(3,6),(0,2)]),
  (6,9,.pairs [(7,10),(0,5),(1,2)]),
  (7,10,.pairs [(1,5),(0,2),(3,6)]),
  (9,5,.pairs [(3,6),(7,10),(0,1)]),
  (10,7,.ref 0)]
theorem good25 : Safe q25 := by
  have u : known p25 := by
    unfold p25
    apply knows good4
    exact emptyKnown
  exact proved (n:=11) (T:=t25) u (by decide +kernel)
def q26 : Goals := [2560,546,584,32801,15]
def p26 : List Goals := [q5]
def t26 : List Entry := [(0,9,.pairs [(5,15),(1,2)]),
  (1,9,.pairs [(0,2),(5,15)]),
  (2,9,.pairs [(0,1),(5,15)]),
  (3,9,.pairs [(0,1),(5,15)]),
  (5,9,.pairs [(0,15),(1,2)]),
  (6,9,.pairs [(0,5),(1,2)]),
  (9,11,.ref 0),
  (11,9,.pairs [(0,5),(1,2)]),
  (15,9,.pairs [(0,5),(1,2)])]
theorem good26 : Safe q26 := by
  have u : known p26 := by
    unfold p26
    apply knows good5
    exact emptyKnown
  exact proved (n:=16) (T:=t26) u (by decide +kernel)
def q27 : Goals := [4112,112,546,15,4680]
def p27 : List Goals := []
def t27 : List Entry := [(0,1,.pairs [(4,12),(5,6),(3,9)]),
  (1,5,.pairs [(4,12),(0,2),(3,6)]),
  (2,1,.pairs [(4,12),(5,6),(3,9)]),
  (3,12,.pairs [(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(5,6),(1,9),(0,2)]),
  (5,4,.pairs [(1,9),(0,2),(3,6)]),
  (6,4,.pairs [(1,5),(0,2),(3,9)]),
  (9,5,.pairs [(4,12),(3,6),(0,1)]),
  (12,4,.pairs [(1,5),(0,2),(3,6)])]
theorem good27 : Safe q27 := by
  have u : known p27 := by
    unfold p27
    exact emptyKnown
  exact proved (n:=13) (T:=t27) u (by decide +kernel)
def q28 : Goals := [18432,7,546,2816,32801]
def p28 : List Goals := [q0,q11]
def t28 : List Entry := [(0,1,.pairs [(11,14),(8,9),(5,15)]),
  (1,5,.pairs [(0,2),(11,14),(8,9)]),
  (2,0,.pairs [(11,14),(8,9),(1,5)]),
  (5,1,.pairs [(11,14),(8,9),(0,15)]),
  (8,11,.pairs [(0,2),(5,15),(1,9)]),
  (9,11,.ref 0),
  (11,14,.ref 1),
  (14,11,.pairs [(0,2),(5,15),(1,9)]),
  (15,0,.pairs [(11,14),(8,9),(1,5)])]
theorem good28 : Safe q28 := by
  have u : known p28 := by
    unfold p28
    apply knows good0
    apply knows good11
    exact emptyKnown
  exact proved (n:=16) (T:=t28) u (by decide +kernel)
def q29 : Goals := [18432,208,2816,4368,4680]
def p29 : List Goals := [q12]
def t29 : List Entry := [(3,6,.pairs [(11,14),(8,9),(4,12)]),
  (4,8,.pairs [(6,7),(11,14),(3,9)]),
  (6,4,.pairs [(11,14),(8,9),(3,12)]),
  (7,4,.pairs [(11,14),(8,9),(3,6)]),
  (8,11,.pairs [(4,12),(6,7),(3,9)]),
  (9,11,.pairs [(4,7),(8,12),(3,6)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(8,9),(3,6)]),
  (14,11,.pairs [(4,6),(8,12),(3,9)])]
theorem good29 : Safe q29 := by
  have u : known p29 := by
    unfold p29
    apply knows good12
    exact emptyKnown
  exact proved (n:=15) (T:=t29) u (by decide +kernel)
def q30 : Goals := [49152,546,584,32801,15]
def p30 : List Goals := [q4]
def t30 : List Entry := [(0,15,.pairs [(1,2),(5,9),(3,6)]),
  (1,5,.pairs [(14,15),(0,2),(3,6)]),
  (2,0,.pairs [(14,15),(1,5),(3,6)]),
  (3,9,.pairs [(14,15),(0,5),(1,2)]),
  (5,15,.pairs [(1,9),(3,6),(0,2)]),
  (6,9,.pairs [(14,15),(0,5),(1,2)]),
  (9,5,.pairs [(3,6),(14,15),(0,1)]),
  (14,15,.pairs [(1,5),(0,2),(3,6)]),
  (15,14,.ref 0)]
theorem good30 : Safe q30 := by
  have u : known p30 := by
    unfold p30
    apply knows good4
    exact emptyKnown
  exact proved (n:=16) (T:=t30) u (by decide +kernel)
def q31 : Goals := [768,208,4368,15,4680]
def p31 : List Goals := []
def t31 : List Entry := [(0,8,.pairs [(1,2),(4,6),(3,9)]),
  (1,8,.pairs [(0,2),(4,6),(3,9)]),
  (2,8,.pairs [(0,1),(4,6),(3,9)]),
  (3,9,.pairs [(0,1),(4,6),(8,12)]),
  (4,8,.pairs [(6,7),(3,9),(0,1)]),
  (6,4,.pairs [(8,9),(3,12),(0,1)]),
  (7,4,.pairs [(8,9),(3,6),(0,1)]),
  (8,9,.pairs [(4,12),(6,7),(0,1)]),
  (9,8,.pairs [(4,6),(3,12),(0,1)]),
  (12,8,.pairs [(4,6),(3,9),(0,1)])]
theorem good31 : Safe q31 := by
  have u : known p31 := by
    unfold p31
    exact emptyKnown
  exact proved (n:=13) (T:=t31) u (by decide +kernel)
def q32 : Goals := [1152,208,4168,4368,33793,53248]
def p32 : List Goals := [q7]
def t32 : List Entry := [(0,10,.pairs [(4,7),(8,12),(3,6),(14,15)]),
  (3,12,.pairs [(7,10),(4,6),(0,15)]),
  (4,7,.pairs [(8,12),(3,6),(14,15),(0,10)]),
  (6,7,.pairs [(3,12),(4,8),(14,15),(0,10)]),
  (7,10,.ref 0),
  (8,12,.pairs [(7,10),(4,6),(0,15)]),
  (10,7,.pairs [(0,15),(12,14),(3,6),(4,8)]),
  (12,7,.pairs [(3,6),(4,8),(14,15),(0,10)]),
  (14,12,.pairs [(7,10),(4,6),(0,15)]),
  (15,7,.pairs [(0,10),(12,14),(3,6),(4,8)])]
theorem good32 : Safe q32 := by
  have u : known p32 := by
    unfold p32
    apply knows good7
    exact emptyKnown
  exact proved (n:=16) (T:=t32) u (by decide +kernel)
def q33 : Goals := [1152,224,546,584,15,33825]
def p33 : List Goals := [q8]
def t33 : List Entry := [(0,5,.pairs [(7,10),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(0,2),(3,6)]),
  (2,5,.pairs [(7,10),(0,1),(3,6)]),
  (3,6,.pairs [(7,10),(0,2),(5,15),(1,9)]),
  (5,7,.pairs [(1,9),(3,6),(0,2),(10,15)]),
  (6,5,.pairs [(3,9),(7,10),(0,1)]),
  (7,10,.ref 0),
  (9,5,.pairs [(3,6),(7,10),(0,1)]),
  (10,7,.pairs [(1,5),(0,15),(2,3),(6,9)]),
  (15,5,.pairs [(7,10),(3,6),(0,1)])]
theorem good33 : Safe q33 := by
  have u : known p33 := by
    unfold p33
    apply knows good8
    exact emptyKnown
  exact proved (n:=16) (T:=t33) u (by decide +kernel)
def q34 : Goals := [1152,224,546,1057,15,4680]
def p34 : List Goals := []
def t34 : List Entry := [(0,5,.pairs [(7,10),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(0,2),(3,6)]),
  (2,5,.pairs [(7,10),(0,1),(3,6)]),
  (3,5,.pairs [(7,10),(0,1),(6,9)]),
  (5,7,.pairs [(1,9),(0,10),(2,3),(6,12)]),
  (6,5,.pairs [(7,10),(3,9),(0,1)]),
  (7,10,.pairs [(5,6),(1,9),(3,12),(0,2)]),
  (9,5,.pairs [(7,10),(3,6),(0,1)]),
  (10,7,.pairs [(0,5),(1,9),(2,3),(6,12)]),
  (12,5,.pairs [(7,10),(3,6),(0,1)])]
theorem good34 : Safe q34 := by
  have u : known p34 := by
    unfold p34
    exact emptyKnown
  exact proved (n:=13) (T:=t34) u (by decide +kernel)
def q35 : Goals := [18432,3328,4168,4368,33793,53248]
def p35 : List Goals := []
def t35 : List Entry := [(0,10,.pairs [(11,14),(12,15),(3,6),(4,8)]),
  (3,12,.pairs [(11,14),(8,10),(0,15)]),
  (4,12,.pairs [(11,14),(8,10),(0,15)]),
  (6,12,.pairs [(11,14),(8,10),(0,15)]),
  (8,11,.pairs [(4,12),(3,6),(14,15),(0,10)]),
  (10,11,.pairs [(0,15),(12,14),(3,6),(4,8)]),
  (11,14,.pairs [(8,10),(4,12),(3,6),(0,15)]),
  (12,14,.pairs [(3,6),(4,8),(10,11),(0,15)]),
  (14,11,.pairs [(12,15),(3,6),(4,8),(0,10)]),
  (15,14,.pairs [(0,10),(8,11),(4,12),(3,6)])]
theorem good35 : Safe q35 := by
  have u : known p35 := by
    unfold p35
    exact emptyKnown
  exact proved (n:=16) (T:=t35) u (by decide +kernel)
def q36 : Goals := [7,1057,1792,4368,4672,240]
def p36 : List Goals := []
def t36 : List Entry := [(0,10,.pairs [(1,2),(4,8),(5,6),(9,12)]),
  (1,0,.pairs [(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(0,1),(5,10),(6,7),(9,12)]),
  (5,10,.pairs [(0,1),(4,7),(8,12),(6,9)]),
  (6,9,.pairs [(0,1),(5,10),(4,7),(8,12)]),
  (7,4,.pairs [(0,1),(5,10),(8,9),(6,12)]),
  (8,9,.pairs [(4,12),(0,1),(5,10),(6,7)]),
  (9,8,.pairs [(6,12),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(0,5),(1,2),(4,6),(9,12)]),
  (12,8,.pairs [(6,9),(0,1),(5,10),(4,7)])]
theorem good36 : Safe q36 := by
  have u : known p36 := by
    unfold p36
    exact emptyKnown
  exact proved (n:=13) (T:=t36) u (by decide +kernel)
def q37 : Goals := [7,1057,1792,9344,240,8738]
def p37 : List Goals := []
def t37 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,6)]),
  (1,5,.pairs [(0,2),(8,9),(7,10)]),
  (2,0,.pairs [(8,9),(1,5),(4,6),(7,10)]),
  (4,5,.pairs [(0,1),(8,9),(7,10)]),
  (5,10,.pairs [(0,1),(9,13),(4,6)]),
  (6,5,.pairs [(0,1),(8,9),(7,10)]),
  (7,10,.pairs [(0,1),(4,5),(9,13)]),
  (8,10,.pairs [(0,1),(5,9),(4,6)]),
  (9,10,.pairs [(0,1),(5,13),(4,6)]),
  (10,5,.pairs [(8,9),(7,13),(0,1)]),
  (13,10,.pairs [(0,1),(5,9),(4,6)])]
theorem good37 : Safe q37 := by
  have u : known p37 := by
    unfold p37
    exact emptyKnown
  exact proved (n:=14) (T:=t37) u (by decide +kernel)
def q38 : Goals := [7,1057,4672,9344,240,8738]
def p38 : List Goals := []
def t38 : List Entry := [(0,5,.pairs [(1,2),(6,9),(7,10)]),
  (1,5,.pairs [(0,2),(6,9),(7,10)]),
  (2,0,.pairs [(6,9),(4,5),(1,13),(7,10)]),
  (4,5,.pairs [(0,1),(6,9),(7,10)]),
  (5,0,.pairs [(4,6),(9,12),(1,13),(7,10)]),
  (6,5,.pairs [(9,12),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(0,1),(6,9)]),
  (9,5,.pairs [(6,12),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(0,1),(6,9)]),
  (12,6,.pairs [(0,2),(5,10),(7,13),(1,9)]),
  (13,5,.pairs [(7,10),(0,1),(6,9)])]
theorem good38 : Safe q38 := by
  have u : known p38 := by
    unfold p38
    exact emptyKnown
  exact proved (n:=14) (T:=t38) u (by decide +kernel)
def q39 : Goals := [11,1057,1792,4368,240,4680]
def p39 : List Goals := []
def t39 : List Entry := [(0,10,.pairs [(1,3),(4,8),(5,6),(9,12)]),
  (1,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(0,1),(5,10),(6,7),(3,9)]),
  (5,0,.pairs [(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(0,1),(5,10),(8,9),(3,6)]),
  (8,10,.pairs [(4,12),(0,1),(5,6),(3,9)]),
  (9,8,.pairs [(0,1),(5,10),(4,6),(3,12)]),
  (10,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (12,8,.pairs [(0,1),(5,10),(4,6),(3,9)])]
theorem good39 : Safe q39 := by
  have u : known p39 := by
    unfold p39
    exact emptyKnown
  exact proved (n:=13) (T:=t39) u (by decide +kernel)
def q40 : Goals := [11,1057,9344,240,4680,8738]
def p40 : List Goals := []
def t40 : List Entry := [(0,5,.pairs [(1,3),(6,9),(7,10)]),
  (1,5,.pairs [(0,3),(6,9),(7,10)]),
  (3,0,.pairs [(6,9),(4,5),(1,13),(7,10)]),
  (4,5,.pairs [(0,1),(7,10),(3,6)]),
  (5,0,.pairs [(4,6),(3,9),(1,13),(7,10)]),
  (6,5,.pairs [(0,1),(3,9),(7,10)]),
  (7,5,.pairs [(10,13),(0,1),(3,6)]),
  (9,5,.pairs [(0,1),(3,6),(7,10)]),
  (10,5,.pairs [(7,13),(0,1),(3,6)]),
  (12,3,.pairs [(0,5),(4,6),(1,9),(7,10)]),
  (13,5,.pairs [(7,10),(0,1),(3,6)])]
theorem good40 : Safe q40 := by
  have u : known p40 := by
    unfold p40
    exact emptyKnown
  exact proved (n:=14) (T:=t40) u (by decide +kernel)
def q41 : Goals := [13,1057,1792,4368,240,4680]
def p41 : List Goals := []
def t41 : List Entry := [(0,10,.pairs [(2,3),(4,8),(5,6),(9,12)]),
  (2,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(0,2),(5,10),(6,7),(3,9)]),
  (5,0,.pairs [(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(0,2),(5,10),(8,9),(3,6)]),
  (8,10,.pairs [(4,12),(0,2),(5,6),(3,9)]),
  (9,8,.pairs [(0,2),(5,10),(4,6),(3,12)]),
  (10,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (12,8,.pairs [(0,2),(5,10),(4,6),(3,9)])]
theorem good41 : Safe q41 := by
  have u : known p41 := by
    unfold p41
    exact emptyKnown
  exact proved (n:=13) (T:=t41) u (by decide +kernel)
def q42 : Goals := [33,546,2816,4368,15,4680]
def p42 : List Goals := []
def t42 : List Entry := [(0,5,.pairs [(1,2),(8,9),(4,12),(3,6)]),
  (1,9,.pairs [(0,5),(2,3),(4,8)]),
  (2,0,.pairs [(1,5),(8,9),(4,12),(3,6)]),
  (3,9,.pairs [(0,5),(1,2),(4,8)]),
  (4,8,.pairs [(0,5),(1,9),(2,3),(6,12)]),
  (5,0,.pairs [(1,9),(8,11),(4,12),(3,6)]),
  (6,9,.pairs [(0,5),(1,2),(4,8)]),
  (8,9,.pairs [(0,5),(4,12),(1,2)]),
  (9,5,.pairs [(8,11),(4,12),(3,6),(0,1)]),
  (11,9,.pairs [(0,5),(1,2),(4,8)]),
  (12,9,.pairs [(0,5),(4,8),(1,2)])]
theorem good42 : Safe q42 := by
  have u : known p42 := by
    unfold p42
    exact emptyKnown
  exact proved (n:=13) (T:=t42) u (by decide +kernel)
def q43 : Goals := [33,768,4368,15,240,4680]
def p43 : List Goals := [q12]
def t43 : List Entry := [(0,5,.pairs [(8,9),(4,12),(3,6),(1,2)]),
  (1,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (2,0,.pairs [(8,9),(4,12),(3,6),(5,7)]),
  (3,9,.pairs [(0,5),(1,2),(4,6),(8,12)]),
  (4,8,.pairs [(0,5),(6,7),(1,2),(3,9)]),
  (5,0,.ref 0),
  (6,9,.pairs [(0,5),(4,7),(8,12),(1,2)]),
  (7,5,.pairs [(8,9),(4,12),(3,6),(0,1)]),
  (8,9,.pairs [(0,5),(4,12),(6,7),(1,2)]),
  (9,8,.pairs [(0,5),(1,2),(4,6),(3,12)]),
  (12,8,.pairs [(0,5),(1,2),(4,6),(3,9)])]
theorem good43 : Safe q43 := by
  have u : known p43 := by
    unfold p43
    apply knows good12
    exact emptyKnown
  exact proved (n:=13) (T:=t43) u (by decide +kernel)
def q44 : Goals := [33,8320,15,240,4680,8738]
def p44 : List Goals := []
def t44 : List Entry := [(0,5,.pairs [(7,13),(1,2),(3,6)]),
  (1,5,.pairs [(7,13),(0,2),(3,6)]),
  (2,0,.pairs [(7,13),(4,5),(1,9),(3,6)]),
  (3,0,.pairs [(7,13),(4,5),(1,9),(6,12)]),
  (4,5,.pairs [(7,13),(0,1),(3,6)]),
  (5,0,.pairs [(7,13),(4,6),(1,9),(3,12)]),
  (6,5,.pairs [(7,13),(3,9),(0,1)]),
  (7,13,.pairs [(0,5),(4,6),(1,2),(3,9)]),
  (9,5,.pairs [(7,13),(3,6),(0,1)]),
  (12,5,.pairs [(7,13),(3,6),(0,1)]),
  (13,7,.pairs [(0,5),(1,9),(2,3),(6,12)])]
theorem good44 : Safe q44 := by
  have u : known p44 := by
    unfold p44
    exact emptyKnown
  exact proved (n:=14) (T:=t44) u (by decide +kernel)
def q45 : Goals := [34,72,1152,3328,15,33825]
def p45 : List Goals := [q14,q13]
def t45 : List Entry := [(0,1,.pairs [(3,6),(7,10),(8,11),(5,15)]),
  (1,5,.pairs [(3,6),(0,2),(7,10),(8,11)]),
  (2,1,.pairs [(3,6),(7,10),(8,11),(0,5)]),
  (3,6,.ref 0),
  (5,1,.pairs [(3,6),(7,10),(8,11),(0,15)]),
  (6,3,.pairs [(1,5),(7,10),(8,11),(0,15)]),
  (7,10,.pairs [(1,5),(3,6),(0,2)]),
  (8,10,.pairs [(1,5),(3,6),(0,2)]),
  (10,7,.ref 1),
  (11,10,.pairs [(1,5),(3,6),(0,2)]),
  (15,10,.pairs [(1,5),(3,6),(0,2)])]
theorem good45 : Safe q45 := by
  have u : known p45 := by
    unfold p45
    apply knows good14
    apply knows good13
    exact emptyKnown
  exact proved (n:=16) (T:=t45) u (by decide +kernel)
def q46 : Goals := [34,112,4168,4368,53248,15]
def p46 : List Goals := [q7]
def t46 : List Entry := [(0,1,.pairs [(4,5),(8,12),(3,6),(14,15)]),
  (1,5,.pairs [(0,2),(3,6),(4,8),(12,14)]),
  (2,1,.pairs [(4,5),(8,12),(3,6),(14,15)]),
  (3,12,.pairs [(1,5),(0,2),(4,6)]),
  (4,5,.pairs [(8,12),(3,6),(14,15),(0,1)]),
  (5,1,.ref 0),
  (6,5,.pairs [(3,12),(4,8),(14,15),(0,1)]),
  (8,12,.pairs [(1,5),(4,6),(0,2)]),
  (12,4,.pairs [(1,5),(3,6),(0,2),(14,15)]),
  (14,12,.pairs [(1,5),(4,6),(0,2)]),
  (15,12,.pairs [(1,5),(4,6),(0,2)])]
theorem good46 : Safe q46 := by
  have u : known p46 := by
    unfold p46
    apply knows good7
    exact emptyKnown
  exact proved (n:=16) (T:=t46) u (by decide +kernel)
def q47 : Goals := [34,4168,4368,32801,53248,15]
def p47 : List Goals := []
def t47 : List Entry := [(0,5,.pairs [(1,2),(3,6),(4,8),(12,14)]),
  (1,5,.pairs [(0,2),(3,6),(4,8),(12,14)]),
  (2,1,.pairs [(3,6),(4,8),(0,5),(12,14)]),
  (3,1,.pairs [(6,12),(4,8),(14,15),(0,5)]),
  (4,12,.pairs [(1,5),(0,15),(2,3)]),
  (5,1,.pairs [(0,15),(12,14),(3,6),(4,8)]),
  (6,12,.pairs [(1,5),(0,15),(2,3)]),
  (8,12,.pairs [(1,5),(0,15),(2,3)]),
  (12,15,.pairs [(1,5),(3,6),(0,2),(4,8)]),
  (14,12,.pairs [(1,5),(0,15),(2,3)]),
  (15,5,.pairs [(12,14),(3,6),(4,8),(0,1)])]
theorem good47 : Safe q47 := by
  have u : known p47 := by
    unfold p47
    exact emptyKnown
  exact proved (n:=16) (T:=t47) u (by decide +kernel)
def q48 : Goals := [112,1057,1792,4368,15,4680]
def p48 : List Goals := []
def t48 : List Entry := [(0,5,.pairs [(1,2),(8,9),(4,12),(3,6)]),
  (1,0,.pairs [(4,5),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(4,5),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(0,1),(5,10),(8,9),(4,12)]),
  (4,5,.pairs [(8,12),(9,10),(3,6),(0,1)]),
  (5,4,.pairs [(0,10),(8,9),(1,2),(3,6)]),
  (6,4,.pairs [(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(9,10),(0,5),(1,2),(3,6)]),
  (9,8,.pairs [(4,5),(0,10),(1,2),(3,6)]),
  (10,5,.pairs [(8,9),(4,12),(3,6),(0,1)]),
  (12,4,.pairs [(3,6),(0,1),(5,10),(8,9)])]
theorem good48 : Safe q48 := by
  have u : known p48 := by
    unfold p48
    exact emptyKnown
  exact proved (n:=13) (T:=t48) u (by decide +kernel)
def q49 : Goals := [176,1057,1792,4368,4616,15]
def p49 : List Goals := []
def t49 : List Entry := [(0,5,.pairs [(1,2),(8,10),(4,12),(3,9)]),
  (1,0,.pairs [(5,7),(8,10),(4,12),(3,9)]),
  (2,0,.pairs [(5,7),(8,10),(4,12),(3,9)]),
  (3,9,.pairs [(0,1),(5,10),(4,7),(8,12)]),
  (4,8,.pairs [(5,7),(0,10),(1,2),(3,9)]),
  (5,4,.pairs [(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(9,10),(0,5),(3,12),(1,2)]),
  (9,8,.pairs [(3,12),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(0,5),(4,7),(1,2),(3,9)]),
  (12,4,.pairs [(3,9),(8,10),(0,5),(1,2)])]
theorem good49 : Safe q49 := by
  have u : known p49 := by
    unfold p49
    exact emptyKnown
  exact proved (n:=13) (T:=t49) u (by decide +kernel)
def q50 : Goals := [176,1057,1792,9344,15,8738]
def p50 : List Goals := []
def t50 : List Entry := [(0,10,.pairs [(1,2),(4,5),(9,13)]),
  (1,5,.pairs [(0,2),(8,9),(7,10)]),
  (2,10,.pairs [(0,1),(4,5),(9,13)]),
  (3,10,.pairs [(0,1),(4,5),(9,13)]),
  (4,5,.pairs [(8,9),(7,10),(0,1)]),
  (5,10,.pairs [(4,7),(1,9),(0,2)]),
  (7,10,.pairs [(4,5),(1,9),(0,2)]),
  (8,10,.pairs [(4,5),(1,9),(0,2)]),
  (9,10,.pairs [(4,5),(1,13),(0,2)]),
  (10,5,.pairs [(8,9),(7,13),(0,1)]),
  (13,10,.pairs [(4,5),(1,9),(0,2)])]
theorem good50 : Safe q50 := by
  have u : known p50 := by
    unfold p50
    exact emptyKnown
  exact proved (n:=14) (T:=t50) u (by decide +kernel)
def q51 : Goals := [176,1057,4616,9344,15,8738]
def p51 : List Goals := []
def t51 : List Entry := [(0,5,.pairs [(1,2),(3,9),(7,10)]),
  (1,5,.pairs [(0,2),(3,9),(7,10)]),
  (2,5,.pairs [(0,1),(3,9),(7,10)]),
  (3,5,.pairs [(9,12),(0,1),(7,10)]),
  (4,5,.pairs [(3,9),(0,1),(7,10)]),
  (5,7,.pairs [(0,10),(1,2),(9,13),(3,12)]),
  (7,5,.pairs [(10,13),(3,9),(0,1)]),
  (9,5,.pairs [(3,12),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(3,9),(0,1)]),
  (12,3,.pairs [(4,5),(0,10),(7,13),(1,9)]),
  (13,5,.pairs [(7,10),(3,9),(0,1)])]
theorem good51 : Safe q51 := by
  have u : known p51 := by
    unfold p51
    exact emptyKnown
  exact proved (n:=14) (T:=t51) u (by decide +kernel)
def q52 : Goals := [224,1057,1792,9344,15,8738]
def p52 : List Goals := []
def t52 : List Entry := [(0,10,.pairs [(1,2),(5,6),(9,13)]),
  (1,5,.pairs [(0,2),(8,9),(7,10)]),
  (2,10,.pairs [(0,1),(5,6),(9,13)]),
  (3,10,.pairs [(0,1),(5,6),(9,13)]),
  (5,10,.pairs [(6,7),(1,9),(0,2)]),
  (6,5,.pairs [(8,9),(7,10),(0,1)]),
  (7,10,.pairs [(5,6),(1,9),(0,2)]),
  (8,10,.pairs [(5,6),(1,9),(0,2)]),
  (9,10,.pairs [(5,6),(1,13),(0,2)]),
  (10,5,.pairs [(8,9),(7,13),(0,1)]),
  (13,10,.pairs [(5,6),(1,9),(0,2)])]
theorem good52 : Safe q52 := by
  have u : known p52 := by
    unfold p52
    exact emptyKnown
  exact proved (n:=14) (T:=t52) u (by decide +kernel)
def q53 : Goals := [224,1057,9344,15,4680,8738]
def p53 : List Goals := []
def t53 : List Entry := [(0,5,.pairs [(1,2),(7,10),(3,6)]),
  (1,5,.pairs [(0,2),(7,10),(3,6)]),
  (2,5,.pairs [(0,1),(7,10),(3,6)]),
  (3,5,.pairs [(0,1),(6,9),(7,10)]),
  (5,7,.pairs [(0,10),(1,2),(9,13),(3,6)]),
  (6,5,.pairs [(3,9),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(0,1),(3,6)]),
  (9,5,.pairs [(3,6),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(0,1),(3,6)]),
  (12,5,.pairs [(3,6),(0,1),(7,10)]),
  (13,5,.pairs [(7,10),(0,1),(3,6)])]
theorem good53 : Safe q53 := by
  have u : known p53 := by
    unfold p53
    exact emptyKnown
  exact proved (n:=14) (T:=t53) u (by decide +kernel)
def q54 : Goals := [272,514,584,33793,15,3840]
def p54 : List Goals := [q19]
def t54 : List Entry := [(0,9,.pairs [(4,8),(10,15),(1,2)]),
  (1,9,.pairs [(4,8),(0,2),(10,15)]),
  (2,9,.pairs [(4,8),(0,1),(10,15)]),
  (3,9,.pairs [(4,8),(0,1),(10,15)]),
  (4,8,.pairs [(1,9),(3,6),(0,2),(10,15)]),
  (6,9,.pairs [(4,8),(0,10),(1,2)]),
  (8,4,.ref 0),
  (9,1,.pairs [(3,6),(4,8),(10,11),(0,15)]),
  (10,9,.pairs [(4,8),(0,15),(1,2)]),
  (11,9,.pairs [(4,8),(0,10),(1,2)]),
  (15,9,.pairs [(4,8),(0,10),(1,2)])]
theorem good54 : Safe q54 := by
  have u : known p54 := by
    unfold p54
    apply knows good19
    exact emptyKnown
  exact proved (n:=16) (T:=t54) u (by decide +kernel)
def q55 : Goals := [272,546,584,2816,32801,15]
def p55 : List Goals := [q26,q5]
def t55 : List Entry := [(0,5,.pairs [(4,8),(9,11),(3,6),(1,2)]),
  (1,9,.pairs [(4,8),(0,2),(5,15)]),
  (2,9,.pairs [(4,8),(0,1),(5,15)]),
  (3,9,.pairs [(4,8),(0,1),(5,15)]),
  (4,8,.pairs [(1,5),(0,15),(2,3),(6,9)]),
  (5,9,.pairs [(4,8),(0,15),(1,2)]),
  (6,9,.pairs [(4,8),(0,5),(1,2)]),
  (8,4,.ref 0),
  (9,8,.ref 1),
  (11,9,.pairs [(4,8),(0,5),(1,2)]),
  (15,5,.pairs [(4,8),(9,11),(3,6),(0,1)])]
theorem good55 : Safe q55 := by
  have u : known p55 := by
    unfold p55
    apply knows good26
    apply knows good5
    exact emptyKnown
  exact proved (n:=16) (T:=t55) u (by decide +kernel)
def q56 : Goals := [272,584,1057,1792,15,240]
def p56 : List Goals := []
def t56 : List Entry := [(0,10,.pairs [(4,8),(1,2),(5,6),(3,9)]),
  (1,0,.pairs [(4,8),(9,10),(3,6),(5,7)]),
  (2,0,.pairs [(4,8),(9,10),(3,6),(5,7)]),
  (3,9,.pairs [(4,8),(0,1),(5,10),(6,7)]),
  (4,8,.pairs [(5,6),(3,9),(0,10),(1,2)]),
  (5,4,.pairs [(0,10),(8,9),(3,6),(1,2)]),
  (6,4,.pairs [(3,9),(8,10),(0,5),(1,2)]),
  (7,4,.pairs [(3,6),(0,1),(5,10),(8,9)]),
  (8,4,.pairs [(9,10),(0,5),(3,6),(1,2)]),
  (9,8,.pairs [(3,6),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(0,5),(1,2),(4,6),(3,9)])]
theorem good56 : Safe q56 := by
  have u : known p56 := by
    unfold p56
    exact emptyKnown
  exact proved (n:=11) (T:=t56) u (by decide +kernel)
def q57 : Goals := [272,1152,546,584,15,240]
def p57 : List Goals := [q23,q17]
def t57 : List Entry := [(0,1,.pairs [(4,8),(7,10),(5,6),(3,9)]),
  (1,9,.pairs [(4,8),(7,10),(5,6),(0,2)]),
  (2,1,.pairs [(4,8),(7,10),(5,6),(3,9)]),
  (3,9,.pairs [(4,8),(7,10),(5,6),(0,1)]),
  (4,8,.ref 0),
  (5,4,.pairs [(1,9),(3,6),(0,2),(7,10)]),
  (6,4,.pairs [(3,9),(1,5),(0,2),(7,10)]),
  (7,10,.ref 1),
  (8,4,.pairs [(7,10),(1,5),(0,2),(3,6)]),
  (9,5,.pairs [(3,6),(4,8),(7,10),(0,1)]),
  (10,7,.pairs [(4,8),(1,5),(0,2),(3,6)])]
theorem good57 : Safe q57 := by
  have u : known p57 := by
    unfold p57
    apply knows good23
    apply knows good17
    exact emptyKnown
  exact proved (n:=11) (T:=t57) u (by decide +kernel)
def q58 : Goals := [514,1025,4368,15,3840,4680]
def p58 : List Goals := []
def t58 : List Entry := [(0,10,.pairs [(1,9),(2,3),(6,12),(4,8)]),
  (1,9,.pairs [(0,10),(2,3),(4,8)]),
  (2,0,.pairs [(1,9),(8,10),(4,12),(3,6)]),
  (3,9,.pairs [(0,10),(1,2),(4,8)]),
  (4,9,.pairs [(0,10),(8,12),(1,2)]),
  (6,9,.pairs [(0,10),(1,2),(4,8)]),
  (8,9,.pairs [(0,10),(4,12),(1,2)]),
  (9,1,.pairs [(0,10),(8,11),(4,12),(3,6)]),
  (10,0,.pairs [(1,9),(8,11),(4,12),(3,6)]),
  (11,9,.pairs [(0,10),(1,2),(4,8)]),
  (12,9,.pairs [(4,8),(0,10),(1,2)])]
theorem good58 : Safe q58 := by
  have u : known p58 := by
    unfold p58
    exact emptyKnown
  exact proved (n:=13) (T:=t58) u (by decide +kernel)
def q59 : Goals := [514,1152,584,33793,15,3840]
def p59 : List Goals := [q1,q20]
def t59 : List Entry := [(0,10,.ref 0),
  (1,9,.pairs [(7,10),(0,15),(2,3)]),
  (2,9,.pairs [(7,10),(0,15),(1,3)]),
  (3,9,.pairs [(7,10),(0,15),(1,2)]),
  (6,9,.pairs [(7,10),(0,15),(1,2)]),
  (7,10,.pairs [(1,9),(3,6),(0,2)]),
  (8,9,.pairs [(7,10),(0,15),(1,2)]),
  (9,1,.pairs [(3,6),(7,10),(8,11),(0,15)]),
  (10,7,.ref 1),
  (11,9,.pairs [(7,10),(0,15),(1,2)]),
  (15,10,.pairs [(1,9),(3,6),(0,2)])]
theorem good59 : Safe q59 := by
  have u : known p59 := by
    unfold p59
    apply knows good1
    apply knows good20
    exact emptyKnown
  exact proved (n:=16) (T:=t59) u (by decide +kernel)
def q60 : Goals := [514,1792,4368,33793,15,4680]
def p60 : List Goals := []
def t60 : List Entry := [(0,9,.pairs [(10,15),(1,2),(4,8)]),
  (1,9,.pairs [(0,2),(10,15),(4,8)]),
  (2,9,.pairs [(0,1),(10,15),(4,8)]),
  (3,9,.pairs [(0,1),(10,15),(4,8)]),
  (4,9,.pairs [(8,12),(0,10),(1,2)]),
  (6,9,.pairs [(4,8),(0,10),(1,2)]),
  (8,9,.pairs [(4,12),(0,10),(1,2)]),
  (9,1,.pairs [(8,10),(4,12),(3,6),(0,15)]),
  (10,9,.pairs [(0,15),(1,2),(4,8)]),
  (12,9,.pairs [(4,8),(0,10),(1,2)]),
  (15,9,.pairs [(0,10),(1,2),(4,8)])]
theorem good60 : Safe q60 := by
  have u : known p60 := by
    unfold p60
    exact emptyKnown
  exact proved (n:=16) (T:=t60) u (by decide +kernel)
def q61 : Goals := [514,4112,33793,53248,15,4680]
def p61 : List Goals := [q21]
def t61 : List Entry := [(0,12,.pairs [(1,9),(2,3),(10,15)]),
  (1,9,.pairs [(4,12),(14,15),(0,10),(2,3)]),
  (2,12,.pairs [(1,9),(0,3),(10,15)]),
  (3,12,.pairs [(1,9),(0,2),(10,15)]),
  (4,12,.pairs [(1,9),(0,2),(10,15)]),
  (6,12,.pairs [(1,9),(0,2),(10,15)]),
  (9,1,.pairs [(4,12),(3,6),(14,15),(0,10)]),
  (10,12,.pairs [(1,9),(0,15),(2,3)]),
  (12,4,.ref 0),
  (14,12,.pairs [(1,9),(0,2),(10,15)]),
  (15,12,.pairs [(1,9),(0,10),(2,3)])]
theorem good61 : Safe q61 := by
  have u : known p61 := by
    unfold p61
    apply knows good21
    exact emptyKnown
  exact proved (n:=16) (T:=t61) u (by decide +kernel)
def q62 : Goals := [514,18432,14,4368,3840,4680]
def p62 : List Goals := [q18]
def t62 : List Entry := [(1,9,.pairs [(2,3),(11,14),(4,8)]),
  (2,1,.pairs [(11,14),(8,9),(4,12),(3,6)]),
  (3,9,.pairs [(1,2),(11,14),(4,8)]),
  (4,9,.pairs [(8,12),(11,14),(1,2)]),
  (6,9,.pairs [(11,14),(1,2),(4,8)]),
  (8,9,.pairs [(4,12),(11,14),(1,2)]),
  (9,1,.pairs [(11,14),(8,10),(4,12),(3,6)]),
  (10,9,.pairs [(11,14),(1,2),(4,8)]),
  (11,14,.ref 0),
  (12,9,.pairs [(4,8),(11,14),(1,2)]),
  (14,11,.pairs [(1,9),(2,3),(6,12),(4,8)])]
theorem good62 : Safe q62 := by
  have u : known p62 := by
    unfold p62
    apply knows good18
    exact emptyKnown
  exact proved (n:=15) (T:=t62) u (by decide +kernel)
def q63 : Goals := [514,32769,4368,53248,15,4680]
def p63 : List Goals := []
def t63 : List Entry := [(0,15,.pairs [(1,9),(2,3),(6,12),(4,8)]),
  (1,9,.pairs [(0,15),(2,3),(12,14),(4,8)]),
  (2,0,.pairs [(1,9),(3,6),(4,8),(12,14)]),
  (3,0,.pairs [(1,9),(6,12),(4,8),(14,15)]),
  (4,12,.pairs [(1,9),(0,15),(2,3)]),
  (6,12,.pairs [(1,9),(0,15),(2,3)]),
  (8,12,.pairs [(1,9),(0,15),(2,3)]),
  (9,1,.pairs [(0,15),(12,14),(3,6),(4,8)]),
  (12,15,.pairs [(4,8),(1,9),(3,6),(0,2)]),
  (14,12,.pairs [(1,9),(0,15),(2,3)]),
  (15,0,.pairs [(1,9),(12,14),(3,6),(4,8)])]
theorem good63 : Safe q63 := by
  have u : known p63 := by
    unfold p63
    exact emptyKnown
  exact proved (n:=16) (T:=t63) u (by decide +kernel)
def q64 : Goals := [514,36864,4368,33793,15,4680]
def p64 : List Goals := []
def t64 : List Entry := [(0,15,.pairs [(1,9),(2,3),(6,12),(4,8)]),
  (1,9,.pairs [(12,15),(4,8),(0,10),(2,3)]),
  (2,12,.pairs [(1,9),(0,3),(10,15)]),
  (3,12,.pairs [(1,9),(0,2),(10,15)]),
  (4,12,.pairs [(1,9),(0,2),(10,15)]),
  (6,12,.pairs [(1,9),(0,2),(10,15)]),
  (8,12,.pairs [(1,9),(0,2),(10,15)]),
  (9,1,.pairs [(12,15),(3,6),(4,8),(0,10)]),
  (10,15,.pairs [(1,9),(0,2),(3,6),(4,8)]),
  (12,15,.pairs [(4,8),(1,9),(3,6),(0,2)]),
  (15,12,.pairs [(1,9),(0,10),(2,3)])]
theorem good64 : Safe q64 := by
  have u : known p64 := by
    unfold p64
    exact emptyKnown
  exact proved (n:=16) (T:=t64) u (by decide +kernel)
def q65 : Goals := [520,1152,546,15,3840,33825]
def p65 : List Goals := [q22]
def t65 : List Entry := [(0,9,.pairs [(7,10),(5,15),(1,2)]),
  (1,9,.pairs [(7,10),(0,2),(5,15)]),
  (2,9,.pairs [(7,10),(0,1),(5,15)]),
  (3,9,.pairs [(7,10),(0,1),(5,15)]),
  (5,9,.pairs [(7,10),(0,15),(1,2)]),
  (7,10,.pairs [(3,9),(1,5),(0,2)]),
  (8,9,.pairs [(7,10),(0,5),(1,2)]),
  (9,3,.pairs [(1,5),(7,10),(8,11),(0,15)]),
  (10,7,.ref 0),
  (11,9,.pairs [(7,10),(0,5),(1,2)]),
  (15,10,.pairs [(3,9),(1,5),(0,2)])]
theorem good65 : Safe q65 := by
  have u : known p65 := by
    unfold p65
    apply knows good22
    exact emptyKnown
  exact proved (n:=16) (T:=t65) u (by decide +kernel)
def q66 : Goals := [584,1057,9344,15,240,8738]
def p66 : List Goals := []
def t66 : List Entry := [(0,5,.pairs [(1,2),(3,6),(7,10)]),
  (1,5,.pairs [(0,2),(3,6),(7,10)]),
  (2,0,.pairs [(3,6),(4,5),(1,9),(7,10)]),
  (3,6,.pairs [(0,2),(5,10),(7,13),(1,9)]),
  (4,5,.pairs [(3,6),(0,1),(7,10)]),
  (5,10,.pairs [(4,6),(3,9),(1,13),(0,2)]),
  (6,5,.pairs [(3,9),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(3,6),(0,1)]),
  (9,5,.pairs [(3,6),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(3,6),(0,1)]),
  (13,5,.pairs [(7,10),(3,6),(0,1)])]
theorem good66 : Safe q66 := by
  have u : known p66 := by
    unfold p66
    exact emptyKnown
  exact proved (n:=14) (T:=t66) u (by decide +kernel)
def q67 : Goals := [768,546,4368,32801,15,4680]
def p67 : List Goals := []
def t67 : List Entry := [(0,9,.pairs [(5,15),(1,2),(4,8)]),
  (1,9,.pairs [(0,2),(5,15),(4,8)]),
  (2,9,.pairs [(0,1),(5,15),(4,8)]),
  (3,9,.pairs [(0,1),(5,15),(4,8)]),
  (4,8,.pairs [(1,5),(0,15),(2,3),(6,9)]),
  (5,9,.pairs [(0,15),(1,2),(4,8)]),
  (6,9,.pairs [(4,8),(0,5),(1,2)]),
  (8,9,.pairs [(4,12),(0,5),(1,2)]),
  (9,8,.pairs [(1,5),(0,15),(2,3),(6,12)]),
  (12,9,.pairs [(4,8),(0,5),(1,2)]),
  (15,9,.pairs [(0,5),(1,2),(4,8)])]
theorem good67 : Safe q67 := by
  have u : known p67 := by
    unfold p67
    exact emptyKnown
  exact proved (n:=16) (T:=t67) u (by decide +kernel)
def q68 : Goals := [1025,208,1792,4368,15,4680]
def p68 : List Goals := [q12]
def t68 : List Entry := [(0,10,.pairs [(1,2),(4,6),(8,12),(3,9)]),
  (1,0,.pairs [(4,7),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(4,7),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(0,10),(1,2),(8,9),(4,12)]),
  (4,8,.pairs [(6,7),(0,10),(1,2),(3,9)]),
  (6,4,.pairs [(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(0,10),(8,9),(1,2),(3,6)]),
  (8,10,.pairs [(4,12),(6,7),(3,9),(0,1)]),
  (9,10,.pairs [(4,7),(8,12),(3,6),(0,1)]),
  (10,0,.ref 0),
  (12,4,.pairs [(0,10),(8,9),(3,6),(1,2)])]
theorem good68 : Safe q68 := by
  have u : known p68 := by
    unfold p68
    apply knows good12
    exact emptyKnown
  exact proved (n:=13) (T:=t68) u (by decide +kernel)
def q69 : Goals := [1057,4168,8226,9344,15,240]
def p69 : List Goals := []
def t69 : List Entry := [(0,5,.pairs [(1,2),(3,6),(7,10)]),
  (1,5,.pairs [(0,2),(3,6),(7,10)]),
  (2,5,.pairs [(0,1),(3,6),(7,10)]),
  (3,5,.pairs [(6,12),(0,1),(7,10)]),
  (4,5,.pairs [(3,6),(0,1),(7,10)]),
  (5,10,.pairs [(1,13),(0,2),(4,6),(3,12)]),
  (6,5,.pairs [(3,12),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(3,6),(0,1)]),
  (10,5,.pairs [(7,13),(3,6),(0,1)]),
  (12,3,.pairs [(0,5),(1,13),(7,10),(4,6)]),
  (13,5,.pairs [(7,10),(3,6),(0,1)])]
theorem good69 : Safe q69 := by
  have u : known p69 := by
    unfold p69
    exact emptyKnown
  exact proved (n:=14) (T:=t69) u (by decide +kernel)
def q70 : Goals := [1152,7,546,1792,240,33825]
def p70 : List Goals := [q11]
def t70 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,6)]),
  (1,5,.pairs [(0,2),(7,10),(8,9)]),
  (2,10,.pairs [(0,1),(5,9),(4,6)]),
  (4,5,.pairs [(7,10),(8,9),(0,1)]),
  (5,10,.pairs [(1,9),(0,2),(4,6)]),
  (6,5,.pairs [(7,10),(8,9),(0,1)]),
  (7,10,.pairs [(0,1),(5,9),(4,6)]),
  (8,10,.pairs [(0,1),(5,9),(4,6)]),
  (9,10,.pairs [(1,5),(0,2),(4,6)]),
  (10,7,.ref 0),
  (15,10,.pairs [(0,1),(5,9),(4,6)])]
theorem good70 : Safe q70 := by
  have u : known p70 := by
    unfold p70
    apply knows good11
    exact emptyKnown
  exact proved (n:=16) (T:=t70) u (by decide +kernel)
def q71 : Goals := [1152,176,546,1792,15,33825]
def p71 : List Goals := []
def t71 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,7)]),
  (1,5,.pairs [(7,10),(8,9),(0,2)]),
  (2,10,.pairs [(0,1),(5,9),(4,7)]),
  (3,10,.pairs [(0,1),(5,9),(4,7)]),
  (4,5,.pairs [(7,10),(8,9),(0,1)]),
  (5,10,.pairs [(4,7),(1,9),(0,2)]),
  (7,10,.pairs [(4,5),(1,9),(0,2)]),
  (8,10,.pairs [(4,5),(1,9),(0,2)]),
  (9,10,.pairs [(1,5),(4,7),(0,2)]),
  (10,7,.pairs [(8,9),(1,5),(0,15),(2,3)]),
  (15,10,.pairs [(4,5),(1,9),(0,2)])]
theorem good71 : Safe q71 := by
  have u : known p71 := by
    unfold p71
    exact emptyKnown
  exact proved (n:=16) (T:=t71) u (by decide +kernel)
def q72 : Goals := [1152,224,546,1792,15,33825]
def p72 : List Goals := []
def t72 : List Entry := [(0,10,.pairs [(1,2),(5,9),(6,7)]),
  (1,5,.pairs [(7,10),(8,9),(0,2)]),
  (2,10,.pairs [(0,1),(5,9),(6,7)]),
  (3,10,.pairs [(0,1),(5,9),(6,7)]),
  (5,10,.pairs [(6,7),(1,9),(0,2)]),
  (6,5,.pairs [(7,10),(8,9),(0,1)]),
  (7,10,.pairs [(5,6),(1,9),(0,2)]),
  (8,10,.pairs [(5,6),(1,9),(0,2)]),
  (9,10,.pairs [(1,5),(6,7),(0,2)]),
  (10,7,.pairs [(8,9),(1,5),(0,15),(2,3)]),
  (15,10,.pairs [(5,6),(1,9),(0,2)])]
theorem good72 : Safe q72 := by
  have u : known p72 := by
    unfold p72
    exact emptyKnown
  exact proved (n:=16) (T:=t72) u (by decide +kernel)
def q73 : Goals := [1152,546,584,3584,15,33825]
def p73 : List Goals := [q26]
def t73 : List Entry := [(0,10,.pairs [(1,2),(5,9),(3,6)]),
  (1,9,.pairs [(7,10),(0,2),(5,15)]),
  (2,10,.pairs [(0,1),(5,9),(3,6)]),
  (3,9,.pairs [(7,10),(0,1),(5,15)]),
  (5,9,.pairs [(7,10),(0,15),(1,2)]),
  (6,9,.pairs [(7,10),(0,5),(1,2)]),
  (7,10,.pairs [(1,5),(0,2),(3,6)]),
  (9,10,.pairs [(1,5),(3,6),(0,2)]),
  (10,7,.ref 0),
  (11,10,.pairs [(1,5),(0,2),(3,6)]),
  (15,10,.pairs [(1,5),(0,2),(3,6)])]
theorem good73 : Safe q73 := by
  have u : known p73 := by
    unfold p73
    apply knows good26
    exact emptyKnown
  exact proved (n:=16) (T:=t73) u (by decide +kernel)
def q74 : Goals := [1152,546,1057,15,240,4680]
def p74 : List Goals := []
def t74 : List Entry := [(0,5,.pairs [(7,10),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(0,2),(3,6)]),
  (2,5,.pairs [(7,10),(0,1),(3,6)]),
  (3,5,.pairs [(7,10),(0,1),(6,9)]),
  (4,5,.pairs [(7,10),(0,1),(3,6)]),
  (5,10,.pairs [(1,9),(0,2),(4,6),(3,12)]),
  (6,5,.pairs [(7,10),(3,9),(0,1)]),
  (7,10,.pairs [(4,5),(1,9),(0,2),(3,6)]),
  (9,5,.pairs [(7,10),(3,6),(0,1)]),
  (10,7,.pairs [(0,5),(1,9),(2,3),(6,12)]),
  (12,5,.pairs [(7,10),(3,6),(0,1)])]
theorem good74 : Safe q74 := by
  have u : known p74 := by
    unfold p74
    exact emptyKnown
  exact proved (n:=13) (T:=t74) u (by decide +kernel)
def q75 : Goals := [1152,4112,546,15,240,4680]
def p75 : List Goals := [q27]
def t75 : List Entry := [(0,1,.pairs [(7,10),(4,12),(5,6),(3,9)]),
  (1,5,.pairs [(7,10),(4,12),(0,2),(3,6)]),
  (2,1,.pairs [(7,10),(4,12),(5,6),(3,9)]),
  (3,12,.pairs [(7,10),(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(7,10),(5,6),(1,9),(0,2)]),
  (5,4,.pairs [(1,9),(7,10),(0,2),(3,6)]),
  (6,4,.pairs [(7,10),(1,5),(0,2),(3,9)]),
  (7,10,.ref 0),
  (9,12,.pairs [(1,5),(7,10),(4,6),(0,2)]),
  (10,7,.pairs [(4,12),(1,5),(0,2),(3,6)]),
  (12,4,.pairs [(7,10),(1,5),(0,2),(3,6)])]
theorem good75 : Safe q75 := by
  have u : known p75 := by
    unfold p75
    apply knows good27
    exact emptyKnown
  exact proved (n:=13) (T:=t75) u (by decide +kernel)
def q76 : Goals := [1152,49152,546,584,15,33825]
def p76 : List Goals := [q30,q25]
def t76 : List Entry := [(0,10,.pairs [(14,15),(1,2),(5,9),(3,6)]),
  (1,9,.pairs [(7,10),(14,15),(0,5),(2,3)]),
  (2,1,.pairs [(7,10),(14,15),(0,5),(3,6)]),
  (3,9,.pairs [(7,10),(14,15),(0,5),(1,2)]),
  (5,10,.pairs [(1,9),(3,6),(0,2),(14,15)]),
  (6,9,.pairs [(7,10),(14,15),(0,5),(1,2)]),
  (7,10,.pairs [(14,15),(1,5),(0,2),(3,6)]),
  (9,1,.pairs [(3,6),(7,10),(14,15),(0,5)]),
  (10,7,.ref 0),
  (14,15,.pairs [(7,10),(1,5),(0,2),(3,6)]),
  (15,14,.ref 1)]
theorem good76 : Safe q76 := by
  have u : known p76 := by
    unfold p76
    apply knows good30
    apply knows good25
    exact emptyKnown
  exact proved (n:=16) (T:=t76) u (by decide +kernel)
def q77 : Goals := [1280,1057,4168,4368,15,240]
def p77 : List Goals := []
def t77 : List Entry := [(0,10,.pairs [(1,2),(3,6),(4,5),(8,12)]),
  (1,0,.pairs [(8,10),(4,12),(3,6),(5,7)]),
  (2,0,.pairs [(8,10),(4,12),(3,6),(5,7)]),
  (3,12,.pairs [(8,10),(0,5),(1,2),(4,6)]),
  (4,8,.pairs [(5,6),(0,10),(3,12),(1,2)]),
  (5,10,.pairs [(4,7),(8,12),(3,6),(0,1)]),
  (6,12,.pairs [(8,10),(0,5),(4,7),(1,2)]),
  (7,4,.pairs [(8,10),(0,5),(1,2),(3,6)]),
  (8,10,.pairs [(4,12),(3,6),(5,7),(0,1)]),
  (10,8,.pairs [(0,5),(1,2),(4,6),(3,12)]),
  (12,8,.pairs [(3,6),(0,1),(5,10),(4,7)])]
theorem good77 : Safe q77 := by
  have u : known p77 := by
    unfold p77
    exact emptyKnown
  exact proved (n:=13) (T:=t77) u (by decide +kernel)
def q78 : Goals := [1536,1057,9344,15,240,8738]
def p78 : List Goals := []
def t78 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,6)]),
  (1,10,.pairs [(0,2),(5,9),(4,6)]),
  (2,10,.pairs [(0,1),(5,9),(4,6)]),
  (3,10,.pairs [(0,1),(5,9),(4,6)]),
  (4,10,.pairs [(5,6),(1,9),(0,2)]),
  (5,10,.pairs [(4,6),(1,9),(0,2)]),
  (6,10,.pairs [(4,5),(1,9),(0,2)]),
  (7,10,.pairs [(4,5),(1,9),(0,2)]),
  (9,10,.pairs [(1,5),(0,2),(4,6)]),
  (10,9,.pairs [(0,5),(7,13),(4,6),(1,2)]),
  (13,10,.pairs [(1,5),(0,2),(4,6)])]
theorem good78 : Safe q78 := by
  have u : known p78 := by
    unfold p78
    exact emptyKnown
  exact proved (n:=14) (T:=t78) u (by decide +kernel)
def q79 : Goals := [1536,4112,1057,15,240,4680]
def p79 : List Goals := []
def t79 : List Entry := [(0,10,.pairs [(4,12),(1,2),(5,6),(3,9)]),
  (1,0,.pairs [(9,10),(4,12),(3,6),(5,7)]),
  (2,0,.pairs [(9,10),(4,12),(3,6),(5,7)]),
  (3,9,.pairs [(4,12),(0,1),(5,10),(6,7)]),
  (4,12,.pairs [(9,10),(0,5),(6,7),(1,2)]),
  (5,10,.pairs [(4,12),(6,7),(3,9),(0,1)]),
  (6,4,.pairs [(9,10),(0,5),(3,12),(1,2)]),
  (7,4,.pairs [(9,10),(0,5),(1,2),(3,6)]),
  (9,10,.pairs [(4,12),(3,6),(5,7),(0,1)]),
  (10,9,.pairs [(0,5),(4,12),(6,7),(1,2)]),
  (12,4,.pairs [(9,10),(0,5),(3,6),(1,2)])]
theorem good79 : Safe q79 := by
  have u : known p79 := by
    unfold p79
    exact emptyKnown
  exact proved (n:=13) (T:=t79) u (by decide +kernel)
def q80 : Goals := [4112,112,546,53248,15,4680]
def p80 : List Goals := []
def t80 : List Entry := [(0,12,.pairs [(1,2),(5,9),(4,6)]),
  (1,12,.pairs [(5,9),(4,6),(0,2)]),
  (2,12,.pairs [(0,1),(5,9),(4,6)]),
  (3,12,.pairs [(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(5,6),(1,9),(0,2)]),
  (5,4,.pairs [(1,9),(0,2),(3,6),(12,14)]),
  (6,12,.pairs [(4,5),(1,9),(0,2)]),
  (9,12,.pairs [(1,5),(4,6),(0,2)]),
  (12,4,.pairs [(14,15),(1,5),(0,2),(3,6)]),
  (14,12,.pairs [(4,5),(1,9),(0,2)]),
  (15,12,.pairs [(4,5),(1,9),(0,2)])]
theorem good80 : Safe q80 := by
  have u : known p80 := by
    unfold p80
    exact emptyKnown
  exact proved (n:=16) (T:=t80) u (by decide +kernel)
def q81 : Goals := [4112,546,32801,53248,15,4680]
def p81 : List Goals := [q30]
def t81 : List Entry := [(0,12,.pairs [(5,15),(1,9),(2,3)]),
  (1,12,.pairs [(5,9),(0,15),(2,3)]),
  (2,12,.pairs [(0,3),(5,15),(1,9)]),
  (3,12,.pairs [(0,2),(5,15),(1,9)]),
  (4,12,.pairs [(1,5),(0,15),(2,3)]),
  (5,12,.pairs [(1,9),(0,15),(2,3)]),
  (6,12,.pairs [(1,5),(0,15),(2,3)]),
  (9,12,.pairs [(1,5),(0,15),(2,3)]),
  (12,4,.ref 0),
  (14,12,.pairs [(1,5),(0,15),(2,3)]),
  (15,12,.pairs [(0,5),(1,9),(2,3)])]
theorem good81 : Safe q81 := by
  have u : known p81 := by
    unfold p81
    apply knows good30
    exact emptyKnown
  exact proved (n:=16) (T:=t81) u (by decide +kernel)
def q82 : Goals := [8448,14,4368,240,4680,8738]
def p82 : List Goals := []
def t82 : List Entry := [(1,13,.pairs [(2,3),(4,8),(5,6),(9,12)]),
  (2,1,.pairs [(8,13),(4,12),(5,6),(3,9)]),
  (3,1,.pairs [(8,13),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(1,2),(5,6),(9,13),(3,12)]),
  (5,13,.pairs [(1,2),(4,6),(8,12),(3,9)]),
  (6,3,.pairs [(8,13),(4,12),(5,7),(1,9)]),
  (7,4,.pairs [(8,13),(1,2),(5,9),(3,6)]),
  (8,13,.pairs [(4,12),(1,2),(5,6),(3,9)]),
  (9,13,.pairs [(1,2),(3,6),(4,5),(8,12)]),
  (12,8,.pairs [(1,2),(3,6),(4,5),(9,13)]),
  (13,8,.pairs [(1,2),(5,9),(4,6),(3,12)])]
theorem good82 : Safe q82 := by
  have u : known p82 := by
    unfold p82
    exact emptyKnown
  exact proved (n:=14) (T:=t82) u (by decide +kernel)
def q83 : Goals := [8448,112,4368,15,4680,8738]
def p83 : List Goals := []
def t83 : List Entry := [(0,8,.pairs [(1,2),(4,5),(9,13),(3,6)]),
  (1,13,.pairs [(0,2),(4,5),(8,12),(3,6)]),
  (2,8,.pairs [(0,1),(4,5),(9,13),(3,6)]),
  (3,6,.pairs [(8,13),(4,12),(0,1),(5,9)]),
  (4,8,.pairs [(5,6),(3,9),(1,13),(0,2)]),
  (5,4,.pairs [(8,13),(1,9),(0,2),(3,6)]),
  (6,4,.pairs [(8,13),(1,5),(0,2),(3,9)]),
  (8,13,.pairs [(4,12),(5,6),(3,9),(0,1)]),
  (9,13,.pairs [(4,5),(8,12),(3,6),(0,1)]),
  (12,8,.pairs [(4,5),(3,6),(0,1),(9,13)]),
  (13,8,.pairs [(4,5),(1,9),(0,2),(3,6)])]
theorem good83 : Safe q83 := by
  have u : known p83 := by
    unfold p83
    exact emptyKnown
  exact proved (n:=14) (T:=t83) u (by decide +kernel)
def q84 : Goals := [8448,208,4368,8706,15,4680]
def p84 : List Goals := []
def t84 : List Entry := [(0,1,.pairs [(8,13),(4,12),(6,7),(3,9)]),
  (1,13,.pairs [(0,2),(4,6),(8,12),(3,9)]),
  (2,1,.pairs [(8,13),(4,12),(6,7),(3,9)]),
  (3,6,.pairs [(8,13),(1,9),(0,2),(4,12)]),
  (4,8,.pairs [(6,7),(3,9),(1,13),(0,2)]),
  (6,4,.pairs [(8,13),(1,9),(3,12),(0,2)]),
  (7,4,.pairs [(8,13),(1,9),(0,2),(3,6)]),
  (8,13,.pairs [(4,12),(6,7),(3,9),(0,1)]),
  (9,13,.pairs [(4,7),(8,12),(3,6),(0,1)]),
  (12,8,.pairs [(4,6),(3,9),(1,13),(0,2)]),
  (13,8,.pairs [(1,9),(0,2),(4,6),(3,12)])]
theorem good84 : Safe q84 := by
  have u : known p84 := by
    unfold p84
    exact emptyKnown
  exact proved (n:=14) (T:=t84) u (by decide +kernel)
def q85 : Goals := [12288,11,4368,240,4680,8738]
def p85 : List Goals := []
def t85 : List Entry := [(0,12,.pairs [(1,3),(5,9),(4,6)]),
  (1,12,.pairs [(0,3),(5,9),(4,6)]),
  (3,12,.pairs [(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(0,1),(5,6),(9,13)]),
  (5,12,.pairs [(0,1),(9,13),(4,6)]),
  (6,12,.pairs [(0,1),(4,5),(9,13)]),
  (7,12,.pairs [(0,1),(4,5),(9,13)]),
  (8,12,.pairs [(0,1),(5,9),(4,6)]),
  (9,12,.pairs [(0,1),(5,13),(4,6)]),
  (12,13,.pairs [(4,8),(0,1),(5,6),(3,9)]),
  (13,12,.pairs [(0,1),(5,9),(4,6)])]
theorem good85 : Safe q85 := by
  have u : known p85 := by
    unfold p85
    exact emptyKnown
  exact proved (n:=14) (T:=t85) u (by decide +kernel)
def q86 : Goals := [12288,14,4368,240,4680,8738]
def p86 : List Goals := []
def t86 : List Entry := [(1,12,.pairs [(2,3),(5,9),(4,6)]),
  (2,12,.pairs [(1,3),(5,9),(4,6)]),
  (3,12,.pairs [(1,2),(5,9),(4,6)]),
  (4,12,.pairs [(1,2),(5,6),(9,13)]),
  (5,12,.pairs [(1,2),(9,13),(4,6)]),
  (6,12,.pairs [(1,2),(4,5),(9,13)]),
  (7,12,.pairs [(1,2),(4,5),(9,13)]),
  (8,12,.pairs [(1,2),(5,9),(4,6)]),
  (9,12,.pairs [(1,2),(5,13),(4,6)]),
  (12,13,.pairs [(4,8),(1,2),(5,6),(3,9)]),
  (13,12,.pairs [(1,2),(5,9),(4,6)])]
theorem good86 : Safe q86 := by
  have u : known p86 := by
    unfold p86
    exact emptyKnown
  exact proved (n:=14) (T:=t86) u (by decide +kernel)
def q87 : Goals := [12288,112,4368,15,4680,8738]
def p87 : List Goals := []
def t87 : List Entry := [(0,12,.pairs [(1,2),(4,5),(9,13)]),
  (1,12,.pairs [(0,2),(4,5),(9,13)]),
  (2,12,.pairs [(0,1),(4,5),(9,13)]),
  (3,12,.pairs [(0,1),(4,5),(9,13)]),
  (4,12,.pairs [(5,6),(1,9),(0,2)]),
  (5,12,.pairs [(4,6),(1,9),(0,2)]),
  (6,12,.pairs [(4,5),(1,9),(0,2)]),
  (8,12,.pairs [(4,5),(1,9),(0,2)]),
  (9,12,.pairs [(4,5),(1,13),(0,2)]),
  (12,13,.pairs [(4,8),(5,6),(3,9),(0,1)]),
  (13,12,.pairs [(4,5),(1,9),(0,2)])]
theorem good87 : Safe q87 := by
  have u : known p87 := by
    unfold p87
    exact emptyKnown
  exact proved (n:=14) (T:=t87) u (by decide +kernel)
def q88 : Goals := [12288,208,4368,8706,15,4680]
def p88 : List Goals := []
def t88 : List Entry := [(0,12,.pairs [(1,2),(9,13),(4,6)]),
  (1,13,.pairs [(0,2),(4,6),(8,12),(3,9)]),
  (2,12,.pairs [(0,1),(9,13),(4,6)]),
  (3,12,.pairs [(0,1),(9,13),(4,6)]),
  (4,12,.pairs [(6,7),(1,9),(0,2)]),
  (6,12,.pairs [(4,7),(1,9),(0,2)]),
  (7,12,.pairs [(4,6),(1,9),(0,2)]),
  (8,12,.pairs [(4,6),(1,9),(0,2)]),
  (9,12,.pairs [(1,13),(0,2),(4,6)]),
  (12,13,.pairs [(4,8),(6,7),(3,9),(0,1)]),
  (13,12,.pairs [(1,9),(0,2),(4,6)])]
theorem good88 : Safe q88 := by
  have u : known p88 := by
    unfold p88
    exact emptyKnown
  exact proved (n:=14) (T:=t88) u (by decide +kernel)
def q89 : Goals := [12288,224,1057,9344,15,4680,8738]
def p89 : List Goals := [q24]
def t89 : List Entry := [(0,5,.pairs [(12,13),(7,10),(1,2),(3,6)]),
  (1,13,.pairs [(0,2),(5,10),(6,7),(3,9)]),
  (2,13,.pairs [(0,1),(5,10),(6,7),(3,9)]),
  (3,13,.pairs [(0,1),(5,10),(6,7),(9,12)]),
  (5,13,.pairs [(6,7),(0,10),(1,2),(3,9)]),
  (6,5,.pairs [(12,13),(3,9),(7,10),(0,1)]),
  (7,13,.pairs [(5,6),(0,10),(1,2),(3,9)]),
  (9,13,.pairs [(5,6),(0,10),(3,12),(1,2)]),
  (10,13,.pairs [(0,5),(6,7),(1,2),(3,9)]),
  (12,13,.pairs [(5,6),(3,9),(0,10),(1,2)]),
  (13,12,.ref 0)]
theorem good89 : Safe q89 := by
  have u : known p89 := by
    unfold p89
    apply knows good24
    exact emptyKnown
  exact proved (n:=14) (T:=t89) u (by decide +kernel)
def q90 : Goals := [12288,4168,4368,8226,15,240]
def p90 : List Goals := []
def t90 : List Entry := [(0,12,.pairs [(1,2),(5,13),(4,6)]),
  (1,12,.pairs [(5,13),(0,2),(4,6)]),
  (2,12,.pairs [(0,1),(5,13),(4,6)]),
  (3,12,.pairs [(0,1),(5,13),(4,6)]),
  (4,12,.pairs [(5,6),(1,13),(0,2)]),
  (5,12,.pairs [(1,13),(0,2),(4,6)]),
  (6,12,.pairs [(4,5),(1,13),(0,2)]),
  (7,12,.pairs [(4,5),(1,13),(0,2)]),
  (8,12,.pairs [(1,5),(0,2),(4,6)]),
  (12,13,.pairs [(3,6),(4,8),(5,7),(0,1)]),
  (13,12,.pairs [(1,5),(0,2),(4,6)])]
theorem good90 : Safe q90 := by
  have u : known p90 := by
    unfold p90
    exact emptyKnown
  exact proved (n:=14) (T:=t90) u (by decide +kernel)
def q91 : Goals := [18432,13,2816,4368,53248,4680]
def p91 : List Goals := []
def t91 : List Entry := [(0,12,.pairs [(2,3),(11,14),(8,9)]),
  (2,12,.pairs [(0,3),(11,14),(8,9)]),
  (3,12,.pairs [(0,2),(11,14),(8,9)]),
  (4,12,.pairs [(11,14),(8,9),(0,2)]),
  (6,12,.pairs [(11,14),(8,9),(0,2)]),
  (8,11,.pairs [(4,12),(14,15),(0,2),(3,6)]),
  (9,11,.pairs [(0,2),(3,6),(4,8),(12,14)]),
  (11,14,.pairs [(8,9),(4,12),(3,6),(0,2)]),
  (12,14,.pairs [(4,8),(9,11),(3,6),(0,2)]),
  (14,11,.pairs [(12,15),(4,8),(0,2),(3,6)]),
  (15,12,.pairs [(11,14),(8,9),(0,2)])]
theorem good91 : Safe q91 := by
  have u : known p91 := by
    unfold p91
    exact emptyKnown
  exact proved (n:=16) (T:=t91) u (by decide +kernel)
def q92 : Goals := [18432,14,2816,4368,53248,4680]
def p92 : List Goals := []
def t92 : List Entry := [(1,12,.pairs [(2,3),(11,14),(8,9)]),
  (2,12,.pairs [(1,3),(11,14),(8,9)]),
  (3,12,.pairs [(1,2),(11,14),(8,9)]),
  (4,12,.pairs [(11,14),(8,9),(1,2)]),
  (6,12,.pairs [(11,14),(8,9),(1,2)]),
  (8,11,.pairs [(4,12),(14,15),(1,2),(3,6)]),
  (9,11,.pairs [(1,2),(3,6),(4,8),(12,14)]),
  (11,14,.pairs [(8,9),(4,12),(3,6),(1,2)]),
  (12,14,.pairs [(4,8),(9,11),(3,6),(1,2)]),
  (14,11,.pairs [(12,15),(4,8),(1,2),(3,6)]),
  (15,12,.pairs [(11,14),(8,9),(1,2)])]
theorem good92 : Safe q92 := by
  have u : known p92 := by
    unfold p92
    exact emptyKnown
  exact proved (n:=16) (T:=t92) u (by decide +kernel)
def q93 : Goals := [36864,11,546,4368,240,4680]
def p93 : List Goals := [q15]
def t93 : List Entry := [(0,12,.pairs [(1,3),(5,9),(4,6)]),
  (1,12,.pairs [(0,3),(5,9),(4,6)]),
  (3,12,.pairs [(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(0,1),(5,9),(6,7)]),
  (5,12,.pairs [(1,9),(0,3),(4,6)]),
  (6,12,.pairs [(0,1),(5,9),(4,7)]),
  (7,12,.pairs [(0,1),(5,9),(4,6)]),
  (8,12,.pairs [(0,1),(5,9),(4,6)]),
  (9,12,.pairs [(1,5),(0,3),(4,6)]),
  (12,15,.ref 0),
  (15,12,.pairs [(0,1),(5,9),(4,6)])]
theorem good93 : Safe q93 := by
  have u : known p93 := by
    unfold p93
    apply knows good15
    exact emptyKnown
  exact proved (n:=16) (T:=t93) u (by decide +kernel)
def q94 : Goals := [36864,14,546,4368,240,4680]
def p94 : List Goals := [q16]
def t94 : List Entry := [(1,12,.pairs [(2,3),(5,9),(4,6)]),
  (2,12,.pairs [(1,3),(5,9),(4,6)]),
  (3,12,.pairs [(1,2),(5,9),(4,6)]),
  (4,12,.pairs [(1,2),(5,9),(6,7)]),
  (5,12,.pairs [(1,9),(2,3),(4,6)]),
  (6,12,.pairs [(1,2),(5,9),(4,7)]),
  (7,12,.pairs [(1,2),(5,9),(4,6)]),
  (8,12,.pairs [(1,2),(5,9),(4,6)]),
  (9,12,.pairs [(1,5),(2,3),(4,6)]),
  (12,15,.ref 0),
  (15,12,.pairs [(1,2),(5,9),(4,6)])]
theorem good94 : Safe q94 := by
  have u : known p94 := by
    unfold p94
    apply knows good16
    exact emptyKnown
  exact proved (n:=16) (T:=t94) u (by decide +kernel)
def q95 : Goals := [36864,112,546,4368,15,4680]
def p95 : List Goals := [q17]
def t95 : List Entry := [(0,12,.pairs [(1,2),(5,9),(4,6)]),
  (1,12,.pairs [(5,9),(4,6),(0,2)]),
  (2,12,.pairs [(0,1),(5,9),(4,6)]),
  (3,12,.pairs [(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(5,6),(1,9),(0,2)]),
  (5,12,.pairs [(4,6),(1,9),(0,2)]),
  (6,12,.pairs [(4,5),(1,9),(0,2)]),
  (8,12,.pairs [(4,5),(1,9),(0,2)]),
  (9,12,.pairs [(1,5),(4,6),(0,2)]),
  (12,15,.ref 0),
  (15,12,.pairs [(4,5),(1,9),(0,2)])]
theorem good95 : Safe q95 := by
  have u : known p95 := by
    unfold p95
    apply knows good17
    exact emptyKnown
  exact proved (n:=16) (T:=t95) u (by decide +kernel)
def q96 : Goals := [36864,546,4368,32801,15,4680]
def p96 : List Goals := []
def t96 : List Entry := [(0,15,.pairs [(1,2),(5,9),(3,6),(4,8)]),
  (1,12,.pairs [(5,9),(0,15),(2,3)]),
  (2,12,.pairs [(0,3),(5,15),(1,9)]),
  (3,12,.pairs [(0,2),(5,15),(1,9)]),
  (4,12,.pairs [(1,5),(0,15),(2,3)]),
  (5,15,.pairs [(1,9),(0,2),(3,6),(4,8)]),
  (6,12,.pairs [(1,5),(0,15),(2,3)]),
  (8,12,.pairs [(1,5),(0,15),(2,3)]),
  (9,12,.pairs [(1,5),(0,15),(2,3)]),
  (12,15,.pairs [(4,8),(1,5),(0,2),(3,6)]),
  (15,12,.pairs [(0,5),(1,9),(2,3)])]
theorem good96 : Safe q96 := by
  have u : known p96 := by
    unfold p96
    exact emptyKnown
  exact proved (n:=16) (T:=t96) u (by decide +kernel)
def q97 : Goals := [262400,112,546,4368,15,4680]
def p97 : List Goals := [q27]
def t97 : List Entry := [(0,1,.pairs [(8,18),(4,12),(5,6),(3,9)]),
  (1,5,.pairs [(8,18),(4,12),(0,2),(3,6)]),
  (2,1,.pairs [(8,18),(4,12),(5,6),(3,9)]),
  (3,6,.pairs [(8,18),(4,12),(0,1),(5,9)]),
  (4,8,.pairs [(5,6),(1,9),(3,12),(0,2)]),
  (5,4,.pairs [(1,9),(8,18),(0,2),(3,6)]),
  (6,4,.pairs [(8,18),(1,5),(0,2),(3,9)]),
  (8,18,.ref 0),
  (9,5,.pairs [(8,18),(4,12),(3,6),(0,1)]),
  (12,8,.pairs [(4,5),(1,9),(3,6),(0,2)]),
  (18,8,.pairs [(4,5),(1,9),(0,2),(3,6)])]
theorem good97 : Safe q97 := by
  have u : known p97 := by
    unfold p97
    apply knows good27
    exact emptyKnown
  exact proved (n:=19) (T:=t97) u (by decide +kernel)
def q98 : Goals := [18432,208,2816,4368,15,4680]
def p98 : List Goals := [q31]
def t98 : List Entry := [(0,11,.pairs [(1,2),(4,6),(8,12),(3,9)]),
  (1,11,.pairs [(0,2),(4,6),(8,12),(3,9)]),
  (2,11,.pairs [(0,1),(4,6),(8,12),(3,9)]),
  (3,6,.pairs [(11,14),(8,9),(4,12),(0,1)]),
  (4,8,.pairs [(6,7),(11,14),(3,9),(0,1)]),
  (6,4,.pairs [(11,14),(8,9),(3,12),(0,1)]),
  (7,4,.pairs [(11,14),(8,9),(3,6),(0,1)]),
  (8,11,.pairs [(4,12),(6,7),(3,9),(0,1)]),
  (9,11,.pairs [(4,7),(8,12),(3,6),(0,1)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(8,9),(3,6),(0,1)]),
  (14,11,.pairs [(4,6),(8,12),(3,9),(0,1)])]
theorem good98 : Safe q98 := by
  have u : known p98 := by
    unfold p98
    apply knows good31
    exact emptyKnown
  exact proved (n:=15) (T:=t98) u (by decide +kernel)
def q99 : Goals := [14,1792,4368,9344,270592,240,4680,8738]
def p99 : List Goals := []
def t99 : List Entry := [(1,13,.pairs [(2,3),(8,10),(4,12),(6,9),(5,7)]),
  (2,8,.pairs [(1,3),(6,12),(4,5),(9,13),(7,10)]),
  (3,9,.pairs [(1,2),(4,8),(13,18),(7,10),(5,6)]),
  (4,8,.pairs [(1,2),(5,6),(9,13),(7,10),(3,12)]),
  (5,13,.pairs [(1,2),(4,7),(8,12),(9,10),(3,6)]),
  (6,9,.pairs [(1,2),(4,5),(8,12),(13,18),(7,10)]),
  (7,13,.pairs [(1,2),(4,5),(8,12),(9,10),(3,6)]),
  (8,13,.pairs [(9,10),(4,12),(3,6),(1,2),(5,7)]),
  (9,8,.pairs [(1,2),(5,13),(7,10),(4,6),(3,12)]),
  (10,8,.pairs [(7,13),(1,2),(5,9),(4,6),(3,12)]),
  (12,8,.pairs [(1,2),(3,6),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(1,2),(5,9),(4,6),(3,12)]),
  (18,8,.pairs [(1,2),(5,9),(4,6),(3,12),(7,10)])]
theorem good99 : Safe q99 := by
  have u : known p99 := by
    unfold p99
    exact emptyKnown
  exact proved (n:=19) (T:=t99) u (by decide +kernel)
def q100 : Goals := [14,4368,9344,270592,240,4680,8738]
def p100 : List Goals := []
def t100 : List Entry := [(1,13,.pairs [(2,3),(4,8),(5,6),(9,12)]),
  (2,1,.pairs [(4,8),(13,18),(7,10),(5,6),(3,9)]),
  (3,1,.pairs [(4,8),(13,18),(7,10),(5,6),(9,12)]),
  (4,8,.pairs [(1,2),(5,6),(9,13),(7,10),(3,12)]),
  (5,13,.pairs [(1,2),(4,6),(8,12),(3,9)]),
  (6,13,.pairs [(1,2),(4,5),(8,12),(3,9)]),
  (7,13,.pairs [(1,2),(4,5),(8,12),(3,6)]),
  (8,13,.pairs [(4,12),(1,2),(5,6),(3,9)]),
  (9,13,.pairs [(1,2),(3,6),(4,5),(8,12)]),
  (10,13,.pairs [(1,2),(4,8),(5,6),(3,9)]),
  (12,8,.pairs [(1,2),(3,6),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(1,2),(5,9),(4,6),(3,12)]),
  (18,13,.pairs [(1,2),(4,8),(5,6),(3,9)])]
theorem good100 : Safe q100 := by
  have u : known p100 := by
    unfold p100
    exact emptyKnown
  exact proved (n:=19) (T:=t100) u (by decide +kernel)
def q101 : Goals := [33,18432,2816,4368,15,240,4680]
def p101 : List Goals := [q29,q43]
def t101 : List Entry := [(0,5,.pairs [(11,14),(8,9),(4,12),(3,6),(1,2)]),
  (1,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (2,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (3,9,.pairs [(0,5),(1,2),(11,14),(4,6),(8,12)]),
  (4,8,.pairs [(0,5),(6,7),(11,14),(1,2),(3,9)]),
  (5,0,.ref 0),
  (6,4,.pairs [(0,5),(11,14),(8,9),(3,12),(1,2)]),
  (7,5,.pairs [(11,14),(8,9),(4,12),(3,6),(0,1)]),
  (8,11,.pairs [(0,5),(4,12),(6,7),(3,9),(1,2)]),
  (9,11,.pairs [(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (11,14,.ref 1),
  (12,8,.pairs [(0,5),(11,14),(1,2),(4,6),(3,9)]),
  (14,11,.pairs [(0,5),(1,2),(4,6),(8,12),(3,9)])]
theorem good101 : Safe q101 := by
  have u : known p101 := by
    unfold p101
    apply knows good29
    apply knows good43
    exact emptyKnown
  exact proved (n:=15) (T:=t101) u (by decide +kernel)
def q102 : Goals := [34,1152,4168,4368,53248,15,240,33825]
def p102 : List Goals := [q32,q46,q47]
def t102 : List Entry := [(0,5,.pairs [(7,10),(1,2),(3,6),(4,8),(12,14)]),
  (1,5,.pairs [(7,10),(0,2),(3,6),(4,8),(12,14)]),
  (2,5,.pairs [(7,10),(0,1),(3,6),(4,8),(12,14)]),
  (3,5,.pairs [(7,10),(6,12),(4,8),(14,15),(0,1)]),
  (4,5,.pairs [(7,10),(8,12),(3,6),(14,15),(0,1)]),
  (5,1,.ref 0),
  (6,5,.pairs [(7,10),(3,12),(4,8),(14,15),(0,1)]),
  (7,10,.ref 1),
  (8,12,.pairs [(1,5),(7,10),(4,6),(0,15),(2,3)]),
  (10,7,.ref 2),
  (12,5,.pairs [(3,6),(4,8),(7,10),(14,15),(0,1)]),
  (14,12,.pairs [(1,5),(7,10),(4,6),(0,15),(2,3)]),
  (15,5,.pairs [(7,10),(12,14),(3,6),(4,8),(0,1)])]
theorem good102 : Safe q102 := by
  have u : known p102 := by
    unfold p102
    apply knows good32
    apply knows good46
    apply knows good47
    exact emptyKnown
  exact proved (n:=16) (T:=t102) u (by decide +kernel)
def q103 : Goals := [272,1152,546,584,15,240,3840,33825]
def p103 : List Goals := [q33,q59,q65,q17,q73,q45,q55]
def t103 : List Entry := [(0,5,.pairs [(4,8),(7,10),(9,11),(3,6),(1,2)]),
  (1,9,.pairs [(4,8),(7,10),(5,6),(0,15),(2,3)]),
  (2,9,.pairs [(4,8),(7,10),(5,6),(0,15),(1,3)]),
  (3,9,.pairs [(4,8),(7,10),(5,6),(0,15),(1,2)]),
  (4,8,.ref 0),
  (5,4,.ref 1),
  (6,4,.ref 2),
  (7,10,.ref 3),
  (8,4,.ref 4),
  (9,4,.ref 5),
  (10,7,.ref 6),
  (11,10,.pairs [(4,8),(5,7),(1,9),(3,6),(0,2)]),
  (15,10,.pairs [(4,8),(5,7),(1,9),(3,6),(0,2)])]
theorem good103 : Safe q103 := by
  have u : known p103 := by
    unfold p103
    apply knows good33
    apply knows good59
    apply knows good65
    apply knows good17
    apply knows good73
    apply knows good45
    apply knows good55
    exact emptyKnown
  exact proved (n:=16) (T:=t103) u (by decide +kernel)
def q104 : Goals := [272,18432,584,1057,15,240,3840]
def p104 : List Goals := [q56]
def t104 : List Entry := [(0,5,.pairs [(4,8),(11,14),(9,10),(3,6),(1,2)]),
  (1,0,.pairs [(4,8),(11,14),(9,10),(3,6),(5,7)]),
  (2,0,.pairs [(4,8),(11,14),(9,10),(3,6),(5,7)]),
  (3,6,.pairs [(4,8),(11,14),(9,10),(0,5),(1,2)]),
  (4,8,.pairs [(11,14),(5,6),(3,9),(0,10),(1,2)]),
  (5,4,.pairs [(0,10),(11,14),(8,9),(3,6),(1,2)]),
  (6,4,.pairs [(3,9),(11,14),(8,10),(0,5),(1,2)]),
  (7,4,.pairs [(11,14),(3,6),(0,1),(5,10),(8,9)]),
  (8,4,.pairs [(11,14),(9,10),(0,5),(3,6),(1,2)]),
  (9,8,.pairs [(3,6),(11,14),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(0,5),(11,14),(1,2),(4,6),(3,9)]),
  (11,14,.ref 0),
  (14,11,.pairs [(4,8),(5,6),(3,9),(0,10),(1,2)])]
theorem good104 : Safe q104 := by
  have u : known p104 := by
    unfold p104
    apply knows good56
    exact emptyKnown
  exact proved (n:=15) (T:=t104) u (by decide +kernel)
def q105 : Goals := [272,294912,584,1792,15,240,33825]
def p105 : List Goals := [q56]
def t105 : List Entry := [(0,15,.pairs [(4,8),(9,10),(3,6),(1,2),(5,7)]),
  (1,3,.pairs [(4,8),(9,10),(15,18),(0,5),(6,7)]),
  (2,3,.pairs [(4,8),(9,10),(15,18),(0,5),(6,7)]),
  (3,9,.pairs [(4,8),(15,18),(0,1),(5,10),(6,7)]),
  (4,8,.pairs [(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (5,4,.pairs [(15,18),(0,10),(8,9),(3,6),(1,2)]),
  (6,4,.pairs [(3,9),(8,10),(15,18),(0,5),(1,2)]),
  (7,4,.pairs [(15,18),(3,6),(0,1),(5,10),(8,9)]),
  (8,4,.pairs [(9,10),(3,6),(15,18),(0,5),(1,2)]),
  (9,8,.pairs [(3,6),(15,18),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(15,18),(0,5),(1,2),(4,6),(3,9)]),
  (15,18,.ref 0),
  (18,15,.pairs [(4,8),(9,10),(3,6),(5,7),(0,1)])]
theorem good105 : Safe q105 := by
  have u : known p105 := by
    unfold p105
    apply knows good56
    exact emptyKnown
  exact proved (n:=19) (T:=t105) u (by decide +kernel)
def q106 : Goals := [514,18432,4368,33793,53248,15,3840,4680]
def p106 : List Goals := [q62,q61,q35,q63,q60,q54,q64,q58]
def t106 : List Entry := [(0,15,.ref 0),
  (1,9,.pairs [(11,14),(12,15),(4,8),(0,10),(2,3)]),
  (2,9,.pairs [(11,14),(12,15),(4,8),(0,10),(1,3)]),
  (3,9,.pairs [(11,14),(12,15),(4,8),(0,10),(1,2)]),
  (4,12,.pairs [(1,9),(11,14),(8,10),(0,15),(2,3)]),
  (6,9,.pairs [(11,14),(12,15),(4,8),(0,10),(1,2)]),
  (8,11,.ref 1),
  (9,1,.ref 2),
  (10,11,.ref 3),
  (11,14,.ref 4),
  (12,14,.ref 5),
  (14,11,.ref 6),
  (15,14,.ref 7)]
theorem good106 : Safe q106 := by
  have u : known p106 := by
    unfold p106
    apply knows good62
    apply knows good61
    apply knows good35
    apply knows good63
    apply knows good60
    apply knows good54
    apply knows good64
    apply knows good58
    exact emptyKnown
  exact proved (n:=16) (T:=t106) u (by decide +kernel)
def q107 : Goals := [768,294912,4368,32801,15,240,4680]
def p107 : List Goals := [q31,q43]
def t107 : List Entry := [(0,15,.pairs [(8,9),(4,12),(3,6),(1,2),(5,7)]),
  (1,0,.pairs [(8,9),(4,12),(3,6),(5,7),(15,18)]),
  (2,0,.pairs [(8,9),(4,12),(3,6),(5,7),(15,18)]),
  (3,9,.pairs [(15,18),(0,5),(1,2),(4,6),(8,12)]),
  (4,8,.pairs [(15,18),(0,5),(6,7),(1,2),(3,9)]),
  (5,15,.ref 0),
  (6,9,.pairs [(15,18),(0,5),(4,7),(8,12),(1,2)]),
  (7,4,.pairs [(8,9),(15,18),(0,5),(1,2),(3,6)]),
  (8,9,.pairs [(4,12),(15,18),(0,5),(6,7),(1,2)]),
  (9,8,.pairs [(15,18),(0,5),(1,2),(4,6),(3,12)]),
  (12,8,.pairs [(15,18),(0,5),(1,2),(4,6),(3,9)]),
  (15,18,.ref 1),
  (18,15,.pairs [(8,9),(4,12),(3,6),(5,7),(0,1)])]
theorem good107 : Safe q107 := by
  have u : known p107 := by
    unfold p107
    apply knows good31
    apply knows good43
    exact emptyKnown
  exact proved (n:=19) (T:=t107) u (by decide +kernel)
def q108 : Goals := [1025,18432,208,4368,15,3840,4680]
def p108 : List Goals := [q29,q68]
def t108 : List Entry := [(0,10,.pairs [(11,14),(1,2),(4,6),(8,12),(3,9)]),
  (1,0,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(0,10),(1,2),(11,14),(8,9),(4,12)]),
  (4,8,.pairs [(6,7),(0,10),(11,14),(1,2),(3,9)]),
  (6,4,.pairs [(0,10),(11,14),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(0,10),(11,14),(8,9),(1,2),(3,6)]),
  (8,10,.pairs [(4,12),(6,7),(3,9),(11,14),(0,1)]),
  (9,10,.pairs [(11,14),(4,7),(8,12),(3,6),(0,1)]),
  (10,0,.ref 0),
  (11,14,.ref 1),
  (12,4,.pairs [(0,10),(11,14),(8,9),(3,6),(1,2)]),
  (14,11,.pairs [(0,10),(1,2),(4,6),(8,12),(3,9)])]
theorem good108 : Safe q108 := by
  have u : known p108 := by
    unfold p108
    apply knows good29
    apply knows good68
    exact emptyKnown
  exact proved (n:=15) (T:=t108) u (by decide +kernel)
def q109 : Goals := [1057,1792,4368,9344,15,240,4680,8738]
def p109 : List Goals := []
def t109 : List Entry := [(0,10,.pairs [(1,2),(4,8),(5,6),(9,13),(3,12)]),
  (1,5,.pairs [(0,2),(8,9),(4,12),(3,6),(7,10)]),
  (2,10,.pairs [(0,1),(4,8),(5,6),(9,13),(3,12)]),
  (3,9,.pairs [(0,1),(5,10),(7,13),(4,6),(8,12)]),
  (4,5,.pairs [(8,12),(9,10),(3,6),(7,13),(0,1)]),
  (5,10,.pairs [(4,6),(8,12),(3,9),(1,13),(0,2)]),
  (6,5,.pairs [(8,10),(4,12),(3,9),(7,13),(0,1)]),
  (7,10,.pairs [(4,5),(8,12),(3,6),(0,1),(9,13)]),
  (8,10,.pairs [(4,12),(5,6),(3,9),(1,13),(0,2)]),
  (9,10,.pairs [(3,6),(0,1),(5,13),(4,7),(8,12)]),
  (10,5,.pairs [(8,9),(4,12),(3,6),(7,13),(0,1)]),
  (12,9,.pairs [(4,8),(5,6),(0,10),(7,13),(1,2)]),
  (13,10,.pairs [(1,5),(0,2),(4,6),(8,12),(3,9)])]
theorem good109 : Safe q109 := by
  have u : known p109 := by
    unfold p109
    exact emptyKnown
  exact proved (n:=14) (T:=t109) u (by decide +kernel)
def q110 : Goals := [1152,546,1057,4368,15,240,3840,4680]
def p110 : List Goals := [q42]
def t110 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,7),(8,12),(3,6)]),
  (1,5,.pairs [(7,10),(0,2),(8,9),(4,12),(3,6)]),
  (2,10,.pairs [(0,1),(5,9),(4,7),(8,12),(3,6)]),
  (3,9,.pairs [(7,10),(0,5),(1,2),(4,6),(8,12)]),
  (4,5,.pairs [(7,10),(8,12),(9,11),(3,6),(0,1)]),
  (5,10,.pairs [(1,9),(0,2),(4,7),(8,12),(3,6)]),
  (6,5,.pairs [(7,10),(8,11),(4,12),(3,9),(0,1)]),
  (7,10,.pairs [(4,5),(1,9),(8,12),(3,6),(0,2)]),
  (8,10,.pairs [(4,12),(5,7),(1,9),(3,6),(0,2)]),
  (9,10,.pairs [(1,5),(0,2),(4,7),(8,12),(3,6)]),
  (10,7,.ref 0),
  (11,10,.pairs [(1,5),(0,2),(4,6),(8,12),(3,9)]),
  (12,10,.pairs [(4,8),(5,7),(1,9),(3,6),(0,2)])]
theorem good110 : Safe q110 := by
  have u : known p110 := by
    unfold p110
    apply knows good42
    exact emptyKnown
  exact proved (n:=13) (T:=t110) u (by decide +kernel)
def q111 : Goals := [1152,546,1792,4368,15,240,4680,33825]
def p111 : List Goals := [q67]
def t111 : List Entry := [(0,10,.pairs [(1,2),(5,9),(4,7),(8,12),(3,6)]),
  (1,9,.pairs [(7,10),(0,2),(5,15),(4,6),(8,12)]),
  (2,10,.pairs [(0,1),(5,9),(4,7),(8,12),(3,6)]),
  (3,9,.pairs [(7,10),(0,1),(5,15),(4,6),(8,12)]),
  (4,10,.pairs [(8,12),(5,7),(1,9),(3,6),(0,2)]),
  (5,10,.pairs [(1,9),(0,2),(4,7),(8,12),(3,6)]),
  (6,9,.pairs [(7,10),(4,5),(8,12),(0,15),(1,2)]),
  (7,10,.pairs [(4,5),(1,9),(8,12),(3,6),(0,2)]),
  (8,10,.pairs [(4,12),(5,7),(1,9),(3,6),(0,2)]),
  (9,10,.pairs [(1,5),(0,2),(4,7),(8,12),(3,6)]),
  (10,7,.ref 0),
  (12,9,.pairs [(4,8),(7,10),(5,6),(0,15),(1,2)]),
  (15,10,.pairs [(1,5),(0,2),(4,6),(8,12),(3,9)])]
theorem good111 : Safe q111 := by
  have u : known p111 := by
    unfold p111
    apply knows good67
    exact emptyKnown
  exact proved (n:=16) (T:=t111) u (by decide +kernel)
def q112 : Goals := [1152,4112,546,53248,15,240,4680,33825]
def p112 : List Goals := [q80,q81,q76]
def t112 : List Entry := [(0,5,.pairs [(7,10),(4,12),(14,15),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(4,12),(14,15),(0,2),(3,6)]),
  (2,12,.pairs [(7,10),(0,3),(5,15),(4,6),(1,9)]),
  (3,12,.pairs [(7,10),(0,2),(5,15),(4,6),(1,9)]),
  (4,12,.pairs [(7,10),(5,6),(1,9),(0,15),(2,3)]),
  (5,12,.pairs [(1,9),(7,10),(4,6),(0,15),(2,3)]),
  (6,12,.pairs [(7,10),(4,5),(1,9),(0,15),(2,3)]),
  (7,10,.ref 0),
  (9,12,.pairs [(1,5),(7,10),(4,6),(0,15),(2,3)]),
  (10,7,.ref 1),
  (12,4,.ref 2),
  (14,12,.pairs [(7,10),(4,5),(1,9),(0,15),(2,3)]),
  (15,12,.pairs [(7,10),(0,5),(4,6),(1,9),(2,3)])]
theorem good112 : Safe q112 := by
  have u : known p112 := by
    unfold p112
    apply knows good80
    apply knows good81
    apply knows good76
    exact emptyKnown
  exact proved (n:=16) (T:=t112) u (by decide +kernel)
def q113 : Goals := [1152,18432,7,546,240,3840,33825]
def p113 : List Goals := [q28,q70]
def t113 : List Entry := [(0,10,.pairs [(1,2),(5,9),(11,14),(4,6)]),
  (1,5,.pairs [(0,2),(7,10),(11,14),(8,9)]),
  (2,1,.pairs [(7,10),(11,14),(8,9),(4,5),(0,15)]),
  (4,5,.pairs [(7,10),(11,14),(8,9),(0,1)]),
  (5,10,.pairs [(1,9),(0,2),(11,14),(4,6)]),
  (6,5,.pairs [(7,10),(11,14),(8,9),(0,1)]),
  (7,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (8,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (9,10,.pairs [(1,5),(0,2),(11,14),(4,6)]),
  (10,7,.ref 0),
  (11,14,.ref 1),
  (14,11,.pairs [(7,10),(0,2),(5,15),(4,6),(1,9)]),
  (15,10,.pairs [(11,14),(0,1),(5,9),(4,6)])]
theorem good113 : Safe q113 := by
  have u : known p113 := by
    unfold p113
    apply knows good28
    apply knows good70
    exact emptyKnown
  exact proved (n:=16) (T:=t113) u (by decide +kernel)
def q114 : Goals := [1152,18432,13,4368,53248,3840,4680]
def p114 : List Goals := [q91]
def t114 : List Entry := [(0,12,.pairs [(2,3),(7,10),(11,14),(8,9)]),
  (2,12,.pairs [(0,3),(7,10),(11,14),(8,9)]),
  (3,12,.pairs [(0,2),(7,10),(11,14),(8,9)]),
  (4,12,.pairs [(7,10),(11,14),(8,9),(0,2)]),
  (6,12,.pairs [(7,10),(11,14),(8,9),(0,2)]),
  (7,10,.pairs [(11,14),(12,15),(4,8),(0,2),(3,6)]),
  (8,11,.pairs [(7,10),(4,12),(14,15),(0,2),(3,6)]),
  (9,10,.pairs [(11,14),(12,15),(3,6),(0,2),(4,8)]),
  (10,7,.ref 0),
  (11,14,.pairs [(7,10),(8,9),(4,12),(3,6),(0,2)]),
  (12,14,.pairs [(4,8),(7,10),(9,11),(3,6),(0,2)]),
  (14,11,.pairs [(7,10),(12,15),(4,8),(0,2),(3,6)]),
  (15,12,.pairs [(7,10),(11,14),(8,9),(0,2)])]
theorem good114 : Safe q114 := by
  have u : known p114 := by
    unfold p114
    apply knows good91
    exact emptyKnown
  exact proved (n:=16) (T:=t114) u (by decide +kernel)
def q115 : Goals := [1152,18432,176,546,15,3840,33825]
def p115 : List Goals := [q71]
def t115 : List Entry := [(0,10,.pairs [(11,14),(1,2),(5,9),(4,7)]),
  (1,5,.pairs [(7,10),(11,14),(8,9),(0,2)]),
  (2,10,.pairs [(11,14),(0,1),(5,9),(4,7)]),
  (3,10,.pairs [(11,14),(0,1),(5,9),(4,7)]),
  (4,5,.pairs [(7,10),(11,14),(8,9),(0,1)]),
  (5,10,.pairs [(4,7),(1,9),(11,14),(0,2)]),
  (7,10,.pairs [(4,5),(1,9),(11,14),(0,2)]),
  (8,10,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (9,10,.pairs [(1,5),(4,7),(11,14),(0,2)]),
  (10,7,.pairs [(11,14),(8,9),(1,5),(0,15),(2,3)]),
  (11,14,.ref 0),
  (14,11,.pairs [(7,10),(4,5),(1,9),(0,15),(2,3)]),
  (15,10,.pairs [(11,14),(4,5),(1,9),(0,2)])]
theorem good115 : Safe q115 := by
  have u : known p115 := by
    unfold p115
    apply knows good71
    exact emptyKnown
  exact proved (n:=16) (T:=t115) u (by decide +kernel)
def q116 : Goals := [1152,18432,224,546,15,3840,33825]
def p116 : List Goals := [q72]
def t116 : List Entry := [(0,10,.pairs [(11,14),(1,2),(5,9),(6,7)]),
  (1,5,.pairs [(7,10),(11,14),(8,9),(0,2)]),
  (2,10,.pairs [(11,14),(0,1),(5,9),(6,7)]),
  (3,10,.pairs [(11,14),(0,1),(5,9),(6,7)]),
  (5,10,.pairs [(6,7),(1,9),(11,14),(0,2)]),
  (6,5,.pairs [(7,10),(11,14),(8,9),(0,1)]),
  (7,10,.pairs [(5,6),(1,9),(11,14),(0,2)]),
  (8,10,.pairs [(11,14),(5,6),(1,9),(0,2)]),
  (9,10,.pairs [(1,5),(6,7),(11,14),(0,2)]),
  (10,7,.pairs [(11,14),(8,9),(1,5),(0,15),(2,3)]),
  (11,14,.ref 0),
  (14,11,.pairs [(7,10),(5,6),(1,9),(0,15),(2,3)]),
  (15,10,.pairs [(11,14),(5,6),(1,9),(0,2)])]
theorem good116 : Safe q116 := by
  have u : known p116 := by
    unfold p116
    apply knows good72
    exact emptyKnown
  exact proved (n:=16) (T:=t116) u (by decide +kernel)
def q117 : Goals := [1152,36864,546,4368,15,240,4680,33825]
def p117 : List Goals := [q95,q96,q57]
def t117 : List Entry := [(0,5,.pairs [(7,10),(12,15),(4,8),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(12,15),(4,8),(0,2),(3,6)]),
  (2,12,.pairs [(7,10),(0,3),(5,15),(4,6),(1,9)]),
  (3,12,.pairs [(7,10),(0,2),(5,15),(4,6),(1,9)]),
  (4,12,.pairs [(7,10),(5,6),(1,9),(0,15),(2,3)]),
  (5,12,.pairs [(1,9),(7,10),(4,6),(0,15),(2,3)]),
  (6,12,.pairs [(7,10),(4,5),(1,9),(0,15),(2,3)]),
  (7,10,.ref 0),
  (8,12,.pairs [(7,10),(4,5),(1,9),(0,15),(2,3)]),
  (9,12,.pairs [(1,5),(7,10),(4,6),(0,15),(2,3)]),
  (10,7,.ref 1),
  (12,15,.ref 2),
  (15,12,.pairs [(7,10),(0,5),(4,6),(1,9),(2,3)])]
theorem good117 : Safe q117 := by
  have u : known p117 := by
    unfold p117
    apply knows good95
    apply knows good96
    apply knows good57
    exact emptyKnown
  exact proved (n:=16) (T:=t117) u (by decide +kernel)
def q118 : Goals := [1152,262400,546,4368,15,240,4680]
def p118 : List Goals := [q97,q75]
def t118 : List Entry := [(0,1,.pairs [(7,10),(8,18),(4,12),(5,6),(3,9)]),
  (1,5,.pairs [(7,10),(8,18),(4,12),(0,2),(3,6)]),
  (2,1,.pairs [(7,10),(8,18),(4,12),(5,6),(3,9)]),
  (3,8,.pairs [(7,10),(0,2),(4,5),(1,9),(6,12)]),
  (4,8,.pairs [(7,10),(5,6),(1,9),(3,12),(0,2)]),
  (5,7,.pairs [(1,9),(8,18),(4,12),(3,6),(0,2)]),
  (6,7,.pairs [(8,18),(4,12),(3,9),(1,5),(0,2)]),
  (7,10,.ref 0),
  (8,18,.ref 1),
  (9,5,.pairs [(7,10),(8,18),(4,12),(3,6),(0,1)]),
  (10,7,.pairs [(8,18),(4,12),(1,5),(0,2),(3,6)]),
  (12,8,.pairs [(7,10),(4,5),(1,9),(3,6),(0,2)]),
  (18,8,.pairs [(7,10),(4,5),(1,9),(0,2),(3,6)])]
theorem good118 : Safe q118 := by
  have u : known p118 := by
    unfold p118
    apply knows good97
    apply knows good75
    exact emptyKnown
  exact proved (n:=19) (T:=t118) u (by decide +kernel)
def q119 : Goals := [1152,294912,546,15,240,4680,33825]
def p119 : List Goals := [q74]
def t119 : List Entry := [(0,5,.pairs [(7,10),(15,18),(1,2),(3,6)]),
  (1,5,.pairs [(7,10),(15,18),(0,2),(3,6)]),
  (2,1,.pairs [(7,10),(15,18),(0,5),(4,6),(3,9)]),
  (3,1,.pairs [(7,10),(15,18),(0,5),(4,6),(9,12)]),
  (4,5,.pairs [(7,10),(15,18),(0,1),(3,6)]),
  (5,7,.pairs [(1,9),(15,18),(0,10),(2,3),(6,12)]),
  (6,5,.pairs [(7,10),(15,18),(3,9),(0,1)]),
  (7,10,.pairs [(15,18),(4,5),(1,9),(0,2),(3,6)]),
  (9,5,.pairs [(7,10),(15,18),(3,6),(0,1)]),
  (10,7,.pairs [(15,18),(0,5),(1,9),(2,3),(6,12)]),
  (12,5,.pairs [(7,10),(15,18),(3,6),(0,1)]),
  (15,18,.ref 0),
  (18,15,.pairs [(7,10),(4,5),(1,9),(0,2),(3,6)])]
theorem good119 : Safe q119 := by
  have u : known p119 := by
    unfold p119
    apply knows good74
    exact emptyKnown
  exact proved (n:=19) (T:=t119) u (by decide +kernel)
def q120 : Goals := [1280,294912,4168,4368,15,240,33825]
def p120 : List Goals := [q77]
def t120 : List Entry := [(0,10,.pairs [(15,18),(1,2),(3,6),(4,5),(8,12)]),
  (1,3,.pairs [(8,10),(4,12),(15,18),(0,5),(6,7)]),
  (2,3,.pairs [(8,10),(4,12),(15,18),(0,5),(6,7)]),
  (3,12,.pairs [(8,10),(15,18),(0,5),(1,2),(4,6)]),
  (4,8,.pairs [(15,18),(5,6),(0,10),(3,12),(1,2)]),
  (5,10,.pairs [(15,18),(4,7),(8,12),(3,6),(0,1)]),
  (6,12,.pairs [(8,10),(15,18),(0,5),(4,7),(1,2)]),
  (7,4,.pairs [(8,10),(15,18),(0,5),(1,2),(3,6)]),
  (8,10,.pairs [(4,12),(3,6),(5,7),(15,18),(0,1)]),
  (10,8,.pairs [(15,18),(0,5),(1,2),(4,6),(3,12)]),
  (12,8,.pairs [(3,6),(15,18),(0,1),(5,10),(4,7)]),
  (15,18,.ref 0),
  (18,15,.pairs [(8,10),(4,12),(3,6),(5,7),(0,1)])]
theorem good120 : Safe q120 := by
  have u : known p120 := by
    unfold p120
    apply knows good77
    exact emptyKnown
  exact proved (n:=19) (T:=t120) u (by decide +kernel)
def q121 : Goals := [1536,4112,294912,15,240,4680,33825]
def p121 : List Goals := [q79]
def t121 : List Entry := [(0,10,.pairs [(4,12),(15,18),(1,2),(5,6),(3,9)]),
  (1,0,.pairs [(9,10),(4,12),(3,6),(5,7),(15,18)]),
  (2,0,.pairs [(9,10),(4,12),(3,6),(5,7),(15,18)]),
  (3,9,.pairs [(4,12),(15,18),(0,1),(5,10),(6,7)]),
  (4,12,.pairs [(9,10),(15,18),(0,5),(6,7),(1,2)]),
  (5,10,.pairs [(4,12),(6,7),(3,9),(15,18),(0,1)]),
  (6,4,.pairs [(9,10),(3,12),(15,18),(0,5),(1,2)]),
  (7,4,.pairs [(9,10),(15,18),(0,5),(1,2),(3,6)]),
  (9,10,.pairs [(4,12),(3,6),(5,7),(15,18),(0,1)]),
  (10,9,.pairs [(4,12),(15,18),(0,5),(6,7),(1,2)]),
  (12,4,.pairs [(9,10),(3,6),(15,18),(0,5),(1,2)]),
  (15,18,.ref 0),
  (18,15,.pairs [(9,10),(4,12),(3,6),(5,7),(0,1)])]
theorem good121 : Safe q121 := by
  have u : known p121 := by
    unfold p121
    apply knows good79
    exact emptyKnown
  exact proved (n:=19) (T:=t121) u (by decide +kernel)
def q122 : Goals := [4112,18432,1057,3584,15,240,4680]
def p122 : List Goals := [q79]
def t122 : List Entry := [(0,10,.pairs [(4,12),(11,14),(1,2),(5,6),(3,9)]),
  (1,0,.pairs [(4,12),(11,14),(9,10),(3,6),(5,7)]),
  (2,0,.pairs [(4,12),(11,14),(9,10),(3,6),(5,7)]),
  (3,12,.pairs [(11,14),(9,10),(0,5),(1,2),(4,6)]),
  (4,12,.pairs [(11,14),(9,10),(0,5),(6,7),(1,2)]),
  (5,10,.pairs [(4,12),(6,7),(3,9),(11,14),(0,1)]),
  (6,4,.pairs [(11,14),(9,10),(0,5),(3,12),(1,2)]),
  (7,4,.pairs [(11,14),(9,10),(0,5),(1,2),(3,6)]),
  (9,11,.pairs [(4,12),(3,6),(5,7),(0,10),(1,2)]),
  (10,11,.pairs [(0,5),(4,12),(6,7),(3,9),(1,2)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(9,10),(0,5),(3,6),(1,2)]),
  (14,11,.pairs [(4,12),(5,6),(3,9),(0,10),(1,2)])]
theorem good122 : Safe q122 := by
  have u : known p122 := by
    unfold p122
    apply knows good79
    exact emptyKnown
  exact proved (n:=15) (T:=t122) u (by decide +kernel)
def q123 : Goals := [8320,294912,32801,15,240,4680,8738]
def p123 : List Goals := [q44]
def t123 : List Entry := [(0,5,.pairs [(7,13),(15,18),(1,2),(3,6)]),
  (1,5,.pairs [(7,13),(15,18),(0,2),(3,6)]),
  (2,0,.pairs [(7,13),(15,18),(4,5),(1,9),(3,6)]),
  (3,0,.pairs [(7,13),(15,18),(4,5),(1,9),(6,12)]),
  (4,5,.pairs [(7,13),(15,18),(0,1),(3,6)]),
  (5,15,.pairs [(7,13),(4,6),(1,9),(3,12),(0,2)]),
  (6,5,.pairs [(7,13),(15,18),(3,9),(0,1)]),
  (7,13,.pairs [(15,18),(0,5),(4,6),(1,2),(3,9)]),
  (9,5,.pairs [(7,13),(15,18),(3,6),(0,1)]),
  (12,5,.pairs [(7,13),(15,18),(3,6),(0,1)]),
  (13,7,.pairs [(15,18),(0,5),(1,9),(2,3),(6,12)]),
  (15,18,.ref 0),
  (18,15,.pairs [(7,13),(4,5),(1,9),(0,2),(3,6)])]
theorem good123 : Safe q123 := by
  have u : known p123 := by
    unfold p123
    apply knows good44
    exact emptyKnown
  exact proved (n:=19) (T:=t123) u (by decide +kernel)
def q124 : Goals := [8448,1792,4368,9344,15,240,4680,8738]
def p124 : List Goals := []
def t124 : List Entry := [(0,8,.pairs [(1,2),(5,9),(4,6),(3,12),(7,10)]),
  (1,13,.pairs [(0,2),(8,9),(4,12),(3,6),(5,7)]),
  (2,8,.pairs [(0,1),(5,9),(4,6),(3,12),(7,10)]),
  (3,8,.pairs [(0,1),(6,12),(4,5),(9,13),(7,10)]),
  (4,8,.pairs [(5,6),(3,9),(1,13),(0,2),(7,10)]),
  (5,13,.pairs [(4,7),(8,12),(9,10),(3,6),(0,1)]),
  (6,8,.pairs [(4,5),(3,9),(1,13),(0,2),(7,10)]),
  (7,13,.pairs [(4,5),(8,12),(9,10),(3,6),(0,1)]),
  (8,13,.pairs [(9,10),(4,12),(3,6),(5,7),(0,1)]),
  (9,8,.pairs [(3,6),(0,2),(4,5),(1,13),(7,10)]),
  (10,8,.pairs [(7,13),(4,5),(1,9),(0,2),(3,6)]),
  (12,8,.pairs [(3,6),(0,1),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(4,5),(1,9),(0,2),(3,6)])]
theorem good124 : Safe q124 := by
  have u : known p124 := by
    unfold p124
    exact emptyKnown
  exact proved (n:=14) (T:=t124) u (by decide +kernel)
def q125 : Goals := [8448,4368,9344,15,240,4680,8738]
def p125 : List Goals := []
def t125 : List Entry := [(0,13,.pairs [(1,2),(4,8),(5,6),(3,9)]),
  (1,13,.pairs [(0,2),(4,8),(5,6),(3,9)]),
  (2,13,.pairs [(0,1),(4,8),(5,6),(3,9)]),
  (3,13,.pairs [(0,1),(4,8),(5,6),(9,12)]),
  (4,8,.pairs [(5,6),(3,9),(1,13),(0,2),(7,10)]),
  (5,13,.pairs [(4,6),(8,12),(3,9),(0,1)]),
  (6,13,.pairs [(4,5),(8,12),(3,9),(0,1)]),
  (7,13,.pairs [(4,5),(8,12),(3,6),(0,1)]),
  (8,13,.pairs [(4,12),(5,6),(3,9),(0,1)]),
  (9,13,.pairs [(3,6),(0,1),(4,5),(8,12)]),
  (10,13,.pairs [(4,8),(5,6),(3,9),(0,1)]),
  (12,8,.pairs [(3,6),(0,1),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(4,5),(1,9),(0,2),(3,6)])]
theorem good125 : Safe q125 := by
  have u : known p125 := by
    unfold p125
    exact emptyKnown
  exact proved (n:=14) (T:=t125) u (by decide +kernel)
def q126 : Goals := [12288,1057,4368,9344,15,240,4680,8738]
def p126 : List Goals := []
def t126 : List Entry := [(0,5,.pairs [(12,13),(4,8),(7,10),(1,2),(3,6)]),
  (1,13,.pairs [(0,2),(5,10),(4,6),(8,12),(3,9)]),
  (2,12,.pairs [(0,3),(5,10),(7,13),(4,6),(1,9)]),
  (3,12,.pairs [(0,2),(5,10),(7,13),(4,6),(1,9)]),
  (4,12,.pairs [(5,6),(0,10),(7,13),(1,9),(2,3)]),
  (5,13,.pairs [(0,10),(1,2),(4,6),(8,12),(3,9)]),
  (6,12,.pairs [(4,5),(0,10),(7,13),(1,9),(2,3)]),
  (7,13,.pairs [(4,5),(0,10),(8,12),(1,2),(3,6)]),
  (8,12,.pairs [(0,5),(1,2),(9,13),(7,10),(4,6)]),
  (9,12,.pairs [(0,5),(1,13),(2,3),(7,10),(4,6)]),
  (10,13,.pairs [(0,5),(1,2),(4,6),(8,12),(3,9)]),
  (12,13,.pairs [(4,8),(5,6),(3,9),(0,10),(1,2)]),
  (13,12,.pairs [(7,10),(0,5),(4,6),(1,9),(2,3)])]
theorem good126 : Safe q126 := by
  have u : known p126 := by
    unfold p126
    exact emptyKnown
  exact proved (n:=14) (T:=t126) u (by decide +kernel)
def q127 : Goals := [18432,7,1057,4368,4672,240,3840]
def p127 : List Goals := [q36]
def t127 : List Entry := [(0,5,.pairs [(1,2),(11,14),(8,10),(4,12),(6,9)]),
  (1,0,.pairs [(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (4,12,.pairs [(11,14),(0,1),(5,10),(6,7),(8,9)]),
  (5,10,.pairs [(11,14),(0,1),(4,7),(8,12),(6,9)]),
  (6,12,.pairs [(11,14),(0,1),(5,10),(4,7),(8,9)]),
  (7,4,.pairs [(11,14),(0,1),(5,10),(8,9),(6,12)]),
  (8,11,.pairs [(4,12),(6,9),(5,7),(0,10),(1,2)]),
  (9,11,.pairs [(6,12),(4,8),(5,7),(0,10),(1,2)]),
  (10,11,.pairs [(0,5),(1,2),(4,7),(8,12),(6,9)]),
  (11,14,.ref 0),
  (12,4,.pairs [(6,9),(11,14),(8,10),(0,5),(1,2)]),
  (14,11,.pairs [(0,1),(5,10),(4,7),(8,12),(6,9)])]
theorem good127 : Safe q127 := by
  have u : known p127 := by
    unfold p127
    apply knows good36
    exact emptyKnown
  exact proved (n:=15) (T:=t127) u (by decide +kernel)
def q128 : Goals := [18432,7,1057,9344,240,3840,8738]
def p128 : List Goals := [q37]
def t128 : List Entry := [(0,10,.pairs [(1,2),(11,14),(5,9),(4,6)]),
  (1,5,.pairs [(0,2),(11,14),(8,9),(7,10)]),
  (2,0,.pairs [(11,14),(8,9),(1,5),(4,6),(7,10)]),
  (4,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (5,10,.pairs [(11,14),(0,1),(9,13),(4,6)]),
  (6,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (7,10,.pairs [(11,14),(0,1),(4,5),(9,13)]),
  (8,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (9,10,.pairs [(11,14),(0,1),(5,13),(4,6)]),
  (10,5,.pairs [(7,13),(11,14),(8,9),(0,1)]),
  (11,14,.ref 0),
  (13,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (14,11,.pairs [(0,2),(5,10),(7,13),(4,6),(1,9)])]
theorem good128 : Safe q128 := by
  have u : known p128 := by
    unfold p128
    apply knows good37
    exact emptyKnown
  exact proved (n:=15) (T:=t128) u (by decide +kernel)
def q129 : Goals := [18432,11,546,4368,53248,240,4680]
def p129 : List Goals := [q15,q93]
def t129 : List Entry := [(0,1,.pairs [(11,14),(12,15),(4,8),(5,6),(3,9)]),
  (1,3,.pairs [(5,9),(11,14),(12,15),(4,8),(6,7)]),
  (3,12,.pairs [(0,1),(5,9),(11,14),(4,6)]),
  (4,12,.pairs [(11,14),(0,1),(5,9),(6,7)]),
  (5,1,.pairs [(11,14),(12,15),(4,8),(6,7),(3,9)]),
  (6,12,.pairs [(11,14),(0,1),(5,9),(4,7)]),
  (7,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (8,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (9,12,.pairs [(1,5),(0,3),(11,14),(4,6)]),
  (11,14,.pairs [(0,1),(5,9),(4,7),(8,12),(3,6)]),
  (12,14,.ref 0),
  (14,11,.ref 1),
  (15,12,.pairs [(11,14),(0,1),(5,9),(4,6)])]
theorem good129 : Safe q129 := by
  have u : known p129 := by
    unfold p129
    apply knows good15
    apply knows good93
    exact emptyKnown
  exact proved (n:=16) (T:=t129) u (by decide +kernel)
def q130 : Goals := [18432,11,1057,4368,240,3840,4680]
def p130 : List Goals := [q39]
def t130 : List Entry := [(0,3,.pairs [(5,10),(11,14),(8,9),(4,12),(6,7)]),
  (1,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(11,14),(0,1),(5,10),(6,7),(3,9)]),
  (5,0,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(11,14),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(11,14),(0,1),(5,10),(8,9),(3,6)]),
  (8,11,.pairs [(4,12),(0,1),(5,10),(6,7),(3,9)]),
  (9,11,.pairs [(0,1),(5,10),(4,7),(8,12),(3,6)]),
  (10,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(0,1),(5,10),(8,9),(3,6)]),
  (14,11,.pairs [(0,1),(5,10),(4,6),(8,12),(3,9)])]
theorem good130 : Safe q130 := by
  have u : known p130 := by
    unfold p130
    apply knows good39
    exact emptyKnown
  exact proved (n:=15) (T:=t130) u (by decide +kernel)
def q131 : Goals := [18432,11,4368,28672,240,4680,8738]
def p131 : List Goals := [q85]
def t131 : List Entry := [(0,1,.pairs [(11,14),(12,13),(4,8),(5,6),(3,9)]),
  (1,3,.pairs [(11,14),(12,13),(4,8),(5,9),(6,7)]),
  (3,12,.pairs [(0,1),(11,14),(5,9),(4,6)]),
  (4,12,.pairs [(11,14),(0,1),(5,6),(9,13)]),
  (5,12,.pairs [(11,14),(0,1),(9,13),(4,6)]),
  (6,12,.pairs [(11,14),(0,1),(4,5),(9,13)]),
  (7,12,.pairs [(11,14),(0,1),(4,5),(9,13)]),
  (8,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (9,12,.pairs [(11,14),(0,1),(5,13),(4,6)]),
  (11,14,.pairs [(0,1),(4,8),(5,6),(9,13),(3,12)]),
  (12,14,.pairs [(4,8),(0,1),(5,7),(9,13),(3,6)]),
  (13,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (14,11,.ref 0)]
theorem good131 : Safe q131 := by
  have u : known p131 := by
    unfold p131
    apply knows good85
    exact emptyKnown
  exact proved (n:=15) (T:=t131) u (by decide +kernel)
def q132 : Goals := [18432,13,1057,4368,240,3840,4680]
def p132 : List Goals := [q41]
def t132 : List Entry := [(0,3,.pairs [(5,10),(11,14),(8,9),(4,12),(6,7)]),
  (2,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(11,14),(0,2),(5,10),(6,7),(3,9)]),
  (5,0,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(11,14),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(11,14),(0,2),(5,10),(8,9),(3,6)]),
  (8,11,.pairs [(4,12),(0,2),(5,10),(6,7),(3,9)]),
  (9,11,.pairs [(0,2),(5,10),(4,7),(8,12),(3,6)]),
  (10,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(0,2),(5,10),(8,9),(3,6)]),
  (14,11,.pairs [(0,2),(5,10),(4,6),(8,12),(3,9)])]
theorem good132 : Safe q132 := by
  have u : known p132 := by
    unfold p132
    apply knows good41
    exact emptyKnown
  exact proved (n:=15) (T:=t132) u (by decide +kernel)
def q133 : Goals := [18432,14,546,4368,53248,240,4680]
def p133 : List Goals := [q16,q94]
def t133 : List Entry := [(1,3,.pairs [(5,9),(11,14),(12,15),(4,8),(6,7)]),
  (2,1,.pairs [(11,14),(12,15),(4,8),(5,6),(3,9)]),
  (3,12,.pairs [(1,2),(5,9),(11,14),(4,6)]),
  (4,12,.pairs [(11,14),(1,2),(5,9),(6,7)]),
  (5,1,.pairs [(11,14),(12,15),(4,8),(6,7),(3,9)]),
  (6,12,.pairs [(11,14),(1,2),(5,9),(4,7)]),
  (7,12,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (8,12,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (9,12,.pairs [(1,5),(2,3),(11,14),(4,6)]),
  (11,14,.pairs [(1,2),(5,9),(4,7),(8,12),(3,6)]),
  (12,14,.ref 0),
  (14,11,.ref 1),
  (15,12,.pairs [(11,14),(1,2),(5,9),(4,6)])]
theorem good133 : Safe q133 := by
  have u : known p133 := by
    unfold p133
    apply knows good16
    apply knows good94
    exact emptyKnown
  exact proved (n:=16) (T:=t133) u (by decide +kernel)
def q134 : Goals := [18432,14,4368,28672,240,4680,8738]
def p134 : List Goals := [q86]
def t134 : List Entry := [(1,3,.pairs [(11,14),(12,13),(4,8),(5,9),(6,7)]),
  (2,1,.pairs [(11,14),(12,13),(4,8),(5,6),(3,9)]),
  (3,12,.pairs [(1,2),(11,14),(5,9),(4,6)]),
  (4,12,.pairs [(11,14),(1,2),(5,6),(9,13)]),
  (5,12,.pairs [(11,14),(1,2),(9,13),(4,6)]),
  (6,12,.pairs [(11,14),(1,2),(4,5),(9,13)]),
  (7,12,.pairs [(11,14),(1,2),(4,5),(9,13)]),
  (8,12,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (9,12,.pairs [(11,14),(1,2),(5,13),(4,6)]),
  (11,14,.pairs [(1,2),(4,8),(5,6),(9,13),(3,12)]),
  (12,14,.pairs [(4,8),(1,2),(5,7),(9,13),(3,6)]),
  (13,12,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (14,11,.ref 0)]
theorem good134 : Safe q134 := by
  have u : known p134 := by
    unfold p134
    apply knows good86
    exact emptyKnown
  exact proved (n:=15) (T:=t134) u (by decide +kernel)
def q135 : Goals := [18432,112,546,4368,53248,15,4680]
def p135 : List Goals := [q17,q95]
def t135 : List Entry := [(0,12,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (1,5,.pairs [(11,14),(12,15),(4,8),(0,2),(3,6)]),
  (2,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (3,12,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (4,12,.pairs [(5,6),(1,9),(11,14),(0,2)]),
  (5,4,.pairs [(1,9),(11,14),(12,15),(3,6),(0,2)]),
  (6,12,.pairs [(4,5),(1,9),(11,14),(0,2)]),
  (8,12,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (9,12,.pairs [(1,5),(4,6),(11,14),(0,2)]),
  (11,14,.pairs [(4,5),(1,9),(8,12),(3,6),(0,2)]),
  (12,14,.ref 0),
  (14,11,.ref 1),
  (15,12,.pairs [(11,14),(4,5),(1,9),(0,2)])]
theorem good135 : Safe q135 := by
  have u : known p135 := by
    unfold p135
    apply knows good17
    apply knows good95
    exact emptyKnown
  exact proved (n:=16) (T:=t135) u (by decide +kernel)
def q136 : Goals := [18432,112,1057,4368,15,3840,4680]
def p136 : List Goals := [q48]
def t136 : List Entry := [(0,5,.pairs [(11,14),(1,2),(8,9),(4,12),(3,6)]),
  (1,0,.pairs [(11,14),(4,5),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(11,14),(4,5),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(11,14),(0,1),(5,10),(8,9),(4,12)]),
  (4,5,.pairs [(8,12),(11,14),(9,10),(3,6),(0,1)]),
  (5,4,.pairs [(0,10),(11,14),(8,9),(1,2),(3,6)]),
  (6,4,.pairs [(11,14),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(11,14),(9,10),(0,5),(1,2),(3,6)]),
  (9,11,.pairs [(4,5),(0,10),(8,12),(3,6),(1,2)]),
  (10,5,.pairs [(11,14),(8,9),(4,12),(3,6),(0,1)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(3,6),(0,1),(5,10),(8,9)]),
  (14,11,.pairs [(4,5),(0,10),(8,12),(1,2),(3,6)])]
theorem good136 : Safe q136 := by
  have u : known p136 := by
    unfold p136
    apply knows good48
    exact emptyKnown
  exact proved (n:=15) (T:=t136) u (by decide +kernel)
def q137 : Goals := [18432,112,4368,28672,15,4680,8738]
def p137 : List Goals := [q87]
def t137 : List Entry := [(0,12,.pairs [(11,14),(1,2),(4,5),(9,13)]),
  (1,12,.pairs [(11,14),(0,2),(4,5),(9,13)]),
  (2,12,.pairs [(11,14),(0,1),(4,5),(9,13)]),
  (3,12,.pairs [(11,14),(0,1),(4,5),(9,13)]),
  (4,12,.pairs [(5,6),(11,14),(1,9),(0,2)]),
  (5,4,.pairs [(11,14),(12,13),(1,9),(3,6),(0,2)]),
  (6,12,.pairs [(4,5),(11,14),(1,9),(0,2)]),
  (8,12,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (9,12,.pairs [(11,14),(4,5),(1,13),(0,2)]),
  (11,14,.pairs [(4,5),(8,12),(3,6),(0,1),(9,13)]),
  (12,14,.pairs [(4,8),(5,6),(3,9),(1,13),(0,2)]),
  (13,12,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (14,11,.ref 0)]
theorem good137 : Safe q137 := by
  have u : known p137 := by
    unfold p137
    apply knows good87
    exact emptyKnown
  exact proved (n:=15) (T:=t137) u (by decide +kernel)
def q138 : Goals := [18432,176,1057,4368,4616,15,3840]
def p138 : List Goals := [q49]
def t138 : List Entry := [(0,5,.pairs [(11,14),(1,2),(8,10),(4,12),(3,9)]),
  (1,0,.pairs [(11,14),(5,7),(8,10),(4,12),(3,9)]),
  (2,0,.pairs [(11,14),(5,7),(8,10),(4,12),(3,9)]),
  (3,12,.pairs [(11,14),(0,1),(5,10),(4,7),(8,9)]),
  (4,12,.pairs [(5,7),(0,10),(11,14),(8,9),(1,2)]),
  (5,4,.pairs [(0,10),(11,14),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(11,14),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(11,14),(9,10),(0,5),(3,12),(1,2)]),
  (9,11,.pairs [(3,12),(4,8),(5,7),(0,10),(1,2)]),
  (10,11,.pairs [(0,5),(4,7),(8,12),(3,9),(1,2)]),
  (11,14,.ref 0),
  (12,4,.pairs [(3,9),(11,14),(8,10),(0,5),(1,2)]),
  (14,11,.pairs [(4,5),(0,10),(8,12),(3,9),(1,2)])]
theorem good138 : Safe q138 := by
  have u : known p138 := by
    unfold p138
    apply knows good49
    exact emptyKnown
  exact proved (n:=15) (T:=t138) u (by decide +kernel)
def q139 : Goals := [18432,176,1057,9344,15,3840,8738]
def p139 : List Goals := [q50]
def t139 : List Entry := [(0,5,.pairs [(11,14),(1,2),(8,9),(7,10)]),
  (1,5,.pairs [(11,14),(0,2),(8,9),(7,10)]),
  (2,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (3,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (4,5,.pairs [(11,14),(8,9),(7,10),(0,1)]),
  (5,10,.pairs [(4,7),(11,14),(1,9),(0,2)]),
  (7,5,.pairs [(10,13),(11,14),(8,9),(0,1)]),
  (8,10,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (9,5,.pairs [(11,14),(8,10),(7,13),(0,1)]),
  (10,5,.pairs [(7,13),(11,14),(8,9),(0,1)]),
  (11,14,.ref 0),
  (13,10,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (14,11,.pairs [(4,5),(0,10),(7,13),(1,9),(2,3)])]
theorem good139 : Safe q139 := by
  have u : known p139 := by
    unfold p139
    apply knows good50
    exact emptyKnown
  exact proved (n:=15) (T:=t139) u (by decide +kernel)
def q140 : Goals := [18432,208,4368,8706,28672,15,4680]
def p140 : List Goals := [q88]
def t140 : List Entry := [(0,12,.pairs [(11,14),(1,2),(9,13),(4,6)]),
  (1,13,.pairs [(11,14),(0,2),(4,6),(8,12),(3,9)]),
  (2,12,.pairs [(11,14),(0,1),(9,13),(4,6)]),
  (3,12,.pairs [(11,14),(0,1),(9,13),(4,6)]),
  (4,12,.pairs [(6,7),(11,14),(1,9),(0,2)]),
  (6,12,.pairs [(4,7),(11,14),(1,9),(0,2)]),
  (7,4,.pairs [(11,14),(12,13),(1,9),(3,6),(0,2)]),
  (8,12,.pairs [(11,14),(4,6),(1,9),(0,2)]),
  (9,12,.pairs [(1,13),(11,14),(0,2),(4,6)]),
  (11,14,.pairs [(4,6),(8,12),(3,9),(1,13),(0,2)]),
  (12,14,.pairs [(4,8),(6,7),(3,9),(1,13),(0,2)]),
  (13,12,.pairs [(1,9),(11,14),(0,2),(4,6)]),
  (14,11,.ref 0)]
theorem good140 : Safe q140 := by
  have u : known p140 := by
    unfold p140
    apply knows good88
    exact emptyKnown
  exact proved (n:=15) (T:=t140) u (by decide +kernel)
def q141 : Goals := [18432,224,1057,9344,15,3840,8738]
def p141 : List Goals := [q52]
def t141 : List Entry := [(0,5,.pairs [(11,14),(1,2),(8,9),(7,10)]),
  (1,5,.pairs [(11,14),(0,2),(8,9),(7,10)]),
  (2,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (3,5,.pairs [(11,14),(0,1),(8,9),(7,10)]),
  (5,10,.pairs [(6,7),(11,14),(1,9),(0,2)]),
  (6,5,.pairs [(11,14),(8,9),(7,10),(0,1)]),
  (7,5,.pairs [(10,13),(11,14),(8,9),(0,1)]),
  (8,10,.pairs [(11,14),(5,6),(1,9),(0,2)]),
  (9,5,.pairs [(11,14),(8,10),(7,13),(0,1)]),
  (10,5,.pairs [(7,13),(11,14),(8,9),(0,1)]),
  (11,14,.ref 0),
  (13,10,.pairs [(11,14),(5,6),(1,9),(0,2)]),
  (14,11,.pairs [(5,6),(0,10),(7,13),(1,9),(2,3)])]
theorem good141 : Safe q141 := by
  have u : known p141 := by
    unfold p141
    apply knows good52
    exact emptyKnown
  exact proved (n:=15) (T:=t141) u (by decide +kernel)
def q142 : Goals := [18432,224,1057,9344,28672,15,4680,8738]
def p142 : List Goals := [q53,q34,q89]
def t142 : List Entry := [(0,5,.pairs [(11,14),(12,13),(7,10),(1,2),(3,6)]),
  (1,5,.pairs [(11,14),(12,13),(7,10),(0,2),(3,6)]),
  (2,5,.pairs [(11,14),(12,13),(7,10),(0,1),(3,6)]),
  (3,5,.pairs [(11,14),(12,13),(6,9),(7,10),(0,1)]),
  (5,13,.pairs [(6,7),(0,10),(11,14),(1,2),(3,9)]),
  (6,5,.pairs [(11,14),(12,13),(3,9),(7,10),(0,1)]),
  (7,13,.pairs [(5,6),(0,10),(11,14),(1,2),(3,9)]),
  (9,5,.pairs [(11,14),(12,13),(3,6),(7,10),(0,1)]),
  (10,13,.pairs [(0,5),(6,7),(11,14),(1,2),(3,9)]),
  (11,14,.ref 0),
  (12,13,.pairs [(11,14),(5,6),(3,9),(0,10),(1,2)]),
  (13,14,.ref 1),
  (14,11,.ref 2)]
theorem good142 : Safe q142 := by
  have u : known p142 := by
    unfold p142
    apply knows good53
    apply knows good34
    apply knows good89
    exact emptyKnown
  exact proved (n:=15) (T:=t142) u (by decide +kernel)
def q143 : Goals := [18432,546,2816,4368,32801,53248,15,4680]
def p143 : List Goals := [q92,q63,q81,q47,q67,q55,q96,q42]
def t143 : List Entry := [(0,5,.ref 0),
  (1,9,.pairs [(11,14),(12,15),(0,5),(2,3),(4,8)]),
  (2,9,.pairs [(11,14),(12,15),(0,5),(1,3),(4,8)]),
  (3,9,.pairs [(11,14),(12,15),(0,5),(1,2),(4,8)]),
  (4,12,.pairs [(11,14),(8,9),(1,5),(0,15),(2,3)]),
  (5,11,.ref 1),
  (6,9,.pairs [(11,14),(12,15),(0,5),(4,8),(1,2)]),
  (8,11,.ref 2),
  (9,11,.ref 3),
  (11,14,.ref 4),
  (12,14,.ref 5),
  (14,11,.ref 6),
  (15,14,.ref 7)]
theorem good143 : Safe q143 := by
  have u : known p143 := by
    unfold p143
    apply knows good92
    apply knows good63
    apply knows good81
    apply knows good47
    apply knows good67
    apply knows good55
    apply knows good96
    apply knows good42
    exact emptyKnown
  exact proved (n:=16) (T:=t143) u (by decide +kernel)
def q144 : Goals := [18432,1057,3328,4168,4368,15,240]
def p144 : List Goals := [q77]
def t144 : List Entry := [(0,10,.pairs [(11,14),(1,2),(3,6),(4,5),(8,12)]),
  (1,0,.pairs [(11,14),(8,10),(4,12),(3,6),(5,7)]),
  (2,0,.pairs [(11,14),(8,10),(4,12),(3,6),(5,7)]),
  (3,12,.pairs [(11,14),(8,10),(0,5),(1,2),(4,6)]),
  (4,8,.pairs [(11,14),(5,6),(0,10),(3,12),(1,2)]),
  (5,10,.pairs [(11,14),(4,7),(8,12),(3,6),(0,1)]),
  (6,12,.pairs [(11,14),(8,10),(0,5),(4,7),(1,2)]),
  (7,4,.pairs [(11,14),(8,10),(0,5),(1,2),(3,6)]),
  (8,11,.pairs [(4,12),(3,6),(5,7),(0,10),(1,2)]),
  (10,11,.pairs [(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (11,14,.ref 0),
  (12,8,.pairs [(3,6),(11,14),(0,1),(5,10),(4,7)]),
  (14,11,.pairs [(0,5),(1,2),(4,7),(8,12),(3,6)])]
theorem good144 : Safe q144 := by
  have u : known p144 := by
    unfold p144
    apply knows good77
    exact emptyKnown
  exact proved (n:=15) (T:=t144) u (by decide +kernel)
def q145 : Goals := [18432,1057,3584,9344,15,240,8738]
def p145 : List Goals := [q78]
def t145 : List Entry := [(0,10,.pairs [(11,14),(1,2),(5,9),(4,6)]),
  (1,5,.pairs [(11,14),(9,10),(7,13),(0,2)]),
  (2,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (3,10,.pairs [(11,14),(0,1),(5,9),(4,6)]),
  (4,5,.pairs [(11,14),(9,10),(7,13),(0,1)]),
  (5,10,.pairs [(11,14),(4,6),(1,9),(0,2)]),
  (6,5,.pairs [(11,14),(9,10),(7,13),(0,1)]),
  (7,10,.pairs [(11,14),(4,5),(1,9),(0,2)]),
  (9,10,.pairs [(11,14),(1,5),(0,2),(4,6)]),
  (10,11,.pairs [(0,5),(7,13),(4,6),(1,9),(2,3)]),
  (11,14,.ref 0),
  (13,10,.pairs [(11,14),(1,5),(0,2),(4,6)]),
  (14,11,.pairs [(0,5),(1,2),(9,13),(7,10),(4,6)])]
theorem good145 : Safe q145 := by
  have u : known p145 := by
    unfold p145
    apply knows good78
    exact emptyKnown
  exact proved (n:=15) (T:=t145) u (by decide +kernel)
def q146 : Goals := [18432,4168,4368,8226,28672,15,240]
def p146 : List Goals := [q90]
def t146 : List Entry := [(0,12,.pairs [(11,14),(1,2),(5,13),(4,6)]),
  (1,12,.pairs [(5,13),(11,14),(0,2),(4,6)]),
  (2,12,.pairs [(11,14),(0,1),(5,13),(4,6)]),
  (3,12,.pairs [(11,14),(0,1),(5,13),(4,6)]),
  (4,12,.pairs [(11,14),(5,6),(1,13),(0,2)]),
  (5,12,.pairs [(1,13),(11,14),(0,2),(4,6)]),
  (6,12,.pairs [(11,14),(4,5),(1,13),(0,2)]),
  (7,12,.pairs [(11,14),(4,5),(1,13),(0,2)]),
  (8,12,.pairs [(11,14),(1,5),(0,2),(4,6)]),
  (11,14,.pairs [(3,6),(0,1),(5,13),(4,7),(8,12)]),
  (12,14,.pairs [(3,6),(4,8),(5,7),(1,13),(0,2)]),
  (13,12,.pairs [(1,5),(11,14),(0,2),(4,6)]),
  (14,11,.ref 0)]
theorem good146 : Safe q146 := by
  have u : known p146 := by
    unfold p146
    apply knows good90
    exact emptyKnown
  exact proved (n:=15) (T:=t146) u (by decide +kernel)
def q147 : Goals := [294912,7,1792,4368,4672,240,33825]
def p147 : List Goals := [q36]
def t147 : List Entry := [(0,15,.pairs [(1,2),(8,10),(4,12),(6,9),(5,7)]),
  (1,0,.pairs [(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(15,18),(0,1),(5,10),(6,7),(9,12)]),
  (5,4,.pairs [(15,18),(0,10),(1,2),(8,9),(6,12)]),
  (6,9,.pairs [(15,18),(0,1),(5,10),(4,7),(8,12)]),
  (7,4,.pairs [(15,18),(0,1),(5,10),(8,9),(6,12)]),
  (8,9,.pairs [(4,12),(15,18),(0,1),(5,10),(6,7)]),
  (9,8,.pairs [(6,12),(15,18),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(15,18),(0,5),(1,2),(4,6),(9,12)]),
  (12,8,.pairs [(6,9),(15,18),(0,1),(5,10),(4,7)]),
  (15,18,.ref 0),
  (18,15,.pairs [(0,1),(8,10),(4,12),(6,9),(5,7)])]
theorem good147 : Safe q147 := by
  have u : known p147 := by
    unfold p147
    apply knows good36
    exact emptyKnown
  exact proved (n:=19) (T:=t147) u (by decide +kernel)
def q148 : Goals := [294912,7,4672,9344,240,8738,33825]
def p148 : List Goals := [q38]
def t148 : List Entry := [(0,5,.pairs [(1,2),(15,18),(6,9),(7,10)]),
  (1,5,.pairs [(0,2),(15,18),(6,9),(7,10)]),
  (2,0,.pairs [(15,18),(6,9),(4,5),(1,13),(7,10)]),
  (4,5,.pairs [(15,18),(0,1),(6,9),(7,10)]),
  (5,15,.pairs [(0,2),(4,6),(9,12),(1,13),(7,10)]),
  (6,5,.pairs [(9,12),(15,18),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(15,18),(0,1),(6,9)]),
  (9,5,.pairs [(6,12),(15,18),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(15,18),(0,1),(6,9)]),
  (12,6,.pairs [(15,18),(0,2),(5,10),(7,13),(1,9)]),
  (13,5,.pairs [(7,10),(15,18),(0,1),(6,9)]),
  (15,18,.ref 0),
  (18,15,.pairs [(0,1),(6,12),(4,5),(9,13),(7,10)])]
theorem good148 : Safe q148 := by
  have u : known p148 := by
    unfold p148
    apply knows good38
    exact emptyKnown
  exact proved (n:=19) (T:=t148) u (by decide +kernel)
def q149 : Goals := [294912,11,1792,4368,240,4680,33825]
def p149 : List Goals := [q39]
def t149 : List Entry := [(0,15,.pairs [(1,3),(8,10),(4,12),(6,9),(5,7)]),
  (1,0,.pairs [(15,18),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(15,18),(0,1),(5,10),(6,7),(3,9)]),
  (5,15,.pairs [(0,1),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(15,18),(0,1),(5,10),(8,9),(3,6)]),
  (8,4,.pairs [(9,10),(15,18),(0,5),(1,3),(6,12)]),
  (9,8,.pairs [(15,18),(0,1),(5,10),(4,6),(3,12)]),
  (10,8,.pairs [(15,18),(0,5),(1,3),(4,6),(9,12)]),
  (12,8,.pairs [(15,18),(0,1),(5,10),(4,6),(3,9)]),
  (15,18,.ref 0),
  (18,15,.pairs [(0,1),(8,9),(4,12),(3,6),(5,7)])]
theorem good149 : Safe q149 := by
  have u : known p149 := by
    unfold p149
    apply knows good39
    exact emptyKnown
  exact proved (n:=19) (T:=t149) u (by decide +kernel)
def q150 : Goals := [294912,11,9344,240,4680,8738,33825]
def p150 : List Goals := [q40]
def t150 : List Entry := [(0,5,.pairs [(1,3),(15,18),(6,9),(7,10)]),
  (1,5,.pairs [(0,3),(15,18),(6,9),(7,10)]),
  (3,0,.pairs [(15,18),(6,9),(4,5),(1,13),(7,10)]),
  (4,5,.pairs [(15,18),(0,1),(7,10),(3,6)]),
  (5,15,.pairs [(0,1),(9,13),(7,10),(4,6),(3,12)]),
  (6,5,.pairs [(15,18),(0,1),(3,9),(7,10)]),
  (7,5,.pairs [(10,13),(15,18),(0,1),(3,6)]),
  (9,5,.pairs [(15,18),(0,1),(3,6),(7,10)]),
  (10,5,.pairs [(7,13),(15,18),(0,1),(3,6)]),
  (12,3,.pairs [(15,18),(0,5),(4,6),(1,9),(7,10)]),
  (13,5,.pairs [(7,10),(15,18),(0,1),(3,6)]),
  (15,18,.ref 0),
  (18,15,.pairs [(0,1),(5,9),(4,6),(3,12),(7,10)])]
theorem good150 : Safe q150 := by
  have u : known p150 := by
    unfold p150
    apply knows good40
    exact emptyKnown
  exact proved (n:=19) (T:=t150) u (by decide +kernel)
def q151 : Goals := [294912,13,1792,4368,240,4680,33825]
def p151 : List Goals := [q41]
def t151 : List Entry := [(0,15,.pairs [(2,3),(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(15,18),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(15,18),(0,2),(5,10),(6,7),(3,9)]),
  (5,15,.pairs [(0,2),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(15,18),(0,2),(5,10),(8,9),(3,6)]),
  (8,4,.pairs [(9,10),(15,18),(0,5),(2,3),(6,12)]),
  (9,8,.pairs [(15,18),(0,2),(5,10),(4,6),(3,12)]),
  (10,8,.pairs [(15,18),(0,5),(2,3),(4,6),(9,12)]),
  (12,8,.pairs [(15,18),(0,2),(5,10),(4,6),(3,9)]),
  (15,18,.ref 0),
  (18,15,.pairs [(0,2),(8,9),(4,12),(3,6),(5,7)])]
theorem good151 : Safe q151 := by
  have u : known p151 := by
    unfold p151
    apply knows good41
    exact emptyKnown
  exact proved (n:=19) (T:=t151) u (by decide +kernel)
def q152 : Goals := [294912,14,4368,270592,240,4680,8738]
def p152 : List Goals := [q82]
def t152 : List Entry := [(1,3,.pairs [(15,18),(8,13),(5,9),(4,12),(6,7)]),
  (2,1,.pairs [(15,18),(8,13),(4,12),(5,6),(3,9)]),
  (3,1,.pairs [(15,18),(8,13),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(15,18),(1,2),(5,6),(9,13),(3,12)]),
  (5,1,.pairs [(15,18),(8,13),(4,12),(6,7),(3,9)]),
  (6,3,.pairs [(15,18),(8,13),(4,12),(5,7),(1,9)]),
  (7,4,.pairs [(15,18),(8,13),(1,2),(5,9),(3,6)]),
  (8,18,.pairs [(4,12),(1,2),(5,7),(9,13),(3,6)]),
  (9,1,.pairs [(15,18),(8,13),(4,12),(3,6),(5,7)]),
  (12,8,.pairs [(15,18),(1,2),(3,6),(4,5),(9,13)]),
  (13,18,.pairs [(1,2),(5,9),(4,7),(8,12),(3,6)]),
  (15,18,.pairs [(1,2),(4,8),(5,6),(9,13),(3,12)]),
  (18,15,.ref 0)]
theorem good152 : Safe q152 := by
  have u : known p152 := by
    unfold p152
    apply knows good82
    exact emptyKnown
  exact proved (n:=19) (T:=t152) u (by decide +kernel)
def q153 : Goals := [294912,112,1792,4368,15,4680,33825]
def p153 : List Goals := [q48]
def t153 : List Entry := [(0,15,.pairs [(1,2),(4,5),(8,12),(9,10),(3,6)]),
  (1,0,.pairs [(15,18),(4,5),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(15,18),(4,5),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(15,18),(0,1),(5,10),(8,9),(4,12)]),
  (4,8,.pairs [(5,6),(15,18),(0,10),(1,2),(3,9)]),
  (5,4,.pairs [(15,18),(0,10),(8,9),(1,2),(3,6)]),
  (6,4,.pairs [(15,18),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(9,10),(15,18),(0,5),(1,2),(3,6)]),
  (9,8,.pairs [(15,18),(4,5),(0,10),(1,2),(3,6)]),
  (10,8,.pairs [(15,18),(0,5),(4,6),(1,2),(3,9)]),
  (12,4,.pairs [(15,18),(3,6),(0,1),(5,10),(8,9)]),
  (15,18,.ref 0),
  (18,15,.pairs [(4,5),(8,12),(9,10),(3,6),(0,1)])]
theorem good153 : Safe q153 := by
  have u : known p153 := by
    unfold p153
    apply knows good48
    exact emptyKnown
  exact proved (n:=19) (T:=t153) u (by decide +kernel)
def q154 : Goals := [294912,112,4368,270592,15,4680,8738]
def p154 : List Goals := [q83]
def t154 : List Entry := [(0,18,.pairs [(1,2),(4,5),(8,12),(9,13),(3,6)]),
  (1,5,.pairs [(15,18),(8,13),(4,12),(0,2),(3,6)]),
  (2,18,.pairs [(0,1),(4,5),(8,12),(9,13),(3,6)]),
  (3,6,.pairs [(15,18),(8,13),(4,12),(0,1),(5,9)]),
  (4,8,.pairs [(5,6),(15,18),(3,9),(1,13),(0,2)]),
  (5,4,.pairs [(15,18),(8,13),(1,9),(0,2),(3,6)]),
  (6,4,.pairs [(15,18),(8,13),(1,5),(0,2),(3,9)]),
  (8,18,.pairs [(4,12),(5,6),(3,9),(1,13),(0,2)]),
  (9,5,.pairs [(15,18),(8,13),(4,12),(3,6),(0,1)]),
  (12,4,.pairs [(15,18),(8,13),(1,5),(0,2),(3,6)]),
  (13,18,.pairs [(4,5),(1,9),(8,12),(3,6),(0,2)]),
  (15,18,.pairs [(4,5),(8,12),(3,6),(0,1),(9,13)]),
  (18,15,.ref 0)]
theorem good154 : Safe q154 := by
  have u : known p154 := by
    unfold p154
    apply knows good83
    exact emptyKnown
  exact proved (n:=19) (T:=t154) u (by decide +kernel)
def q155 : Goals := [294912,176,1792,4368,4616,15,33825]
def p155 : List Goals := [q49]
def t155 : List Entry := [(0,15,.pairs [(1,2),(5,7),(8,10),(4,12),(3,9)]),
  (1,3,.pairs [(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (2,3,.pairs [(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (3,9,.pairs [(15,18),(0,1),(5,10),(4,7),(8,12)]),
  (4,8,.pairs [(5,7),(15,18),(0,10),(1,2),(3,9)]),
  (5,4,.pairs [(15,18),(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(15,18),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(9,10),(3,12),(15,18),(0,5),(1,2)]),
  (9,8,.pairs [(3,12),(15,18),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(15,18),(0,5),(4,7),(1,2),(3,9)]),
  (12,4,.pairs [(3,9),(8,10),(15,18),(0,5),(1,2)]),
  (15,18,.ref 0),
  (18,15,.pairs [(5,7),(8,10),(4,12),(3,9),(0,1)])]
theorem good155 : Safe q155 := by
  have u : known p155 := by
    unfold p155
    apply knows good49
    exact emptyKnown
  exact proved (n:=19) (T:=t155) u (by decide +kernel)
def q156 : Goals := [294912,176,4616,9344,15,8738,33825]
def p156 : List Goals := [q51]
def t156 : List Entry := [(0,5,.pairs [(15,18),(1,2),(3,9),(7,10)]),
  (1,5,.pairs [(15,18),(0,2),(3,9),(7,10)]),
  (2,3,.pairs [(15,18),(4,5),(0,10),(7,13),(1,9)]),
  (3,9,.pairs [(15,18),(1,2),(4,5),(0,10),(7,13)]),
  (4,5,.pairs [(15,18),(3,9),(0,1),(7,10)]),
  (5,7,.pairs [(15,18),(0,10),(1,2),(9,13),(3,12)]),
  (7,5,.pairs [(10,13),(15,18),(3,9),(0,1)]),
  (9,5,.pairs [(3,12),(15,18),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(15,18),(3,9),(0,1)]),
  (12,3,.pairs [(15,18),(4,5),(0,10),(7,13),(1,9)]),
  (13,5,.pairs [(7,10),(15,18),(3,9),(0,1)]),
  (15,18,.ref 0),
  (18,15,.pairs [(4,5),(3,9),(1,13),(0,2),(7,10)])]
theorem good156 : Safe q156 := by
  have u : known p156 := by
    unfold p156
    apply knows good51
    exact emptyKnown
  exact proved (n:=19) (T:=t156) u (by decide +kernel)
def q157 : Goals := [294912,208,1792,4368,33793,15,4680]
def p157 : List Goals := [q31,q68]
def t157 : List Entry := [(0,15,.pairs [(1,2),(4,7),(8,12),(9,10),(3,6)]),
  (1,0,.pairs [(15,18),(4,7),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(15,18),(4,7),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(15,18),(0,10),(1,2),(8,9),(4,12)]),
  (4,8,.pairs [(6,7),(15,18),(0,10),(1,2),(3,9)]),
  (6,4,.pairs [(15,18),(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(15,18),(0,10),(8,9),(1,2),(3,6)]),
  (8,10,.pairs [(4,12),(6,7),(3,9),(15,18),(0,1)]),
  (9,8,.pairs [(15,18),(0,10),(1,2),(4,6),(3,12)]),
  (10,15,.ref 0),
  (12,4,.pairs [(15,18),(0,10),(8,9),(3,6),(1,2)]),
  (15,18,.ref 1),
  (18,15,.pairs [(4,7),(8,12),(9,10),(3,6),(0,1)])]
theorem good157 : Safe q157 := by
  have u : known p157 := by
    unfold p157
    apply knows good31
    apply knows good68
    exact emptyKnown
  exact proved (n:=19) (T:=t157) u (by decide +kernel)
def q158 : Goals := [294912,208,4368,8706,270592,15,4680]
def p158 : List Goals := [q84]
def t158 : List Entry := [(0,1,.pairs [(15,18),(8,13),(4,12),(6,7),(3,9)]),
  (1,13,.pairs [(15,18),(0,2),(4,6),(8,12),(3,9)]),
  (2,1,.pairs [(15,18),(8,13),(4,12),(6,7),(3,9)]),
  (3,6,.pairs [(15,18),(8,13),(1,9),(0,2),(4,12)]),
  (4,8,.pairs [(6,7),(15,18),(3,9),(1,13),(0,2)]),
  (6,4,.pairs [(15,18),(8,13),(1,9),(3,12),(0,2)]),
  (7,4,.pairs [(15,18),(8,13),(1,9),(0,2),(3,6)]),
  (8,18,.pairs [(4,12),(6,7),(3,9),(1,13),(0,2)]),
  (9,13,.pairs [(15,18),(4,7),(8,12),(3,6),(0,1)]),
  (12,4,.pairs [(15,18),(8,13),(1,9),(3,6),(0,2)]),
  (13,18,.pairs [(1,9),(0,2),(4,7),(8,12),(3,6)]),
  (15,18,.pairs [(4,6),(8,12),(3,9),(1,13),(0,2)]),
  (18,15,.ref 0)]
theorem good158 : Safe q158 := by
  have u : known p158 := by
    unfold p158
    apply knows good84
    exact emptyKnown
  exact proved (n:=19) (T:=t158) u (by decide +kernel)
def q159 : Goals := [294912,224,9344,15,4680,8738,33825]
def p159 : List Goals := [q53]
def t159 : List Entry := [(0,5,.pairs [(15,18),(1,2),(7,10),(3,6)]),
  (1,5,.pairs [(15,18),(0,2),(7,10),(3,6)]),
  (2,5,.pairs [(15,18),(0,1),(7,10),(3,6)]),
  (3,5,.pairs [(15,18),(0,1),(6,9),(7,10)]),
  (5,7,.pairs [(15,18),(0,10),(1,2),(9,13),(3,6)]),
  (6,5,.pairs [(15,18),(3,9),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(15,18),(0,1),(3,6)]),
  (9,5,.pairs [(15,18),(3,6),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(15,18),(0,1),(3,6)]),
  (12,5,.pairs [(15,18),(3,6),(0,1),(7,10)]),
  (13,5,.pairs [(7,10),(15,18),(0,1),(3,6)]),
  (15,18,.ref 0),
  (18,15,.pairs [(5,6),(3,9),(1,13),(0,2),(7,10)])]
theorem good159 : Safe q159 := by
  have u : known p159 := by
    unfold p159
    apply knows good53
    exact emptyKnown
  exact proved (n:=19) (T:=t159) u (by decide +kernel)
def q160 : Goals := [294912,224,9344,45056,15,4680,8738,33825]
def p160 : List Goals := [q89]
def t160 : List Entry := [(0,15,.pairs [(1,2),(5,6),(9,13),(7,10),(3,12)]),
  (1,13,.pairs [(15,18),(0,2),(5,10),(6,7),(3,9)]),
  (2,15,.pairs [(0,1),(5,6),(9,13),(7,10),(3,12)]),
  (3,15,.pairs [(0,2),(5,6),(9,12),(1,13),(7,10)]),
  (5,15,.pairs [(6,7),(10,13),(1,9),(3,12),(0,2)]),
  (6,5,.pairs [(15,18),(12,13),(3,9),(7,10),(0,1)]),
  (7,13,.pairs [(5,6),(15,18),(0,10),(1,2),(3,9)]),
  (9,13,.pairs [(15,18),(5,6),(0,10),(3,12),(1,2)]),
  (10,15,.pairs [(7,13),(5,6),(1,9),(3,12),(0,2)]),
  (12,15,.pairs [(5,6),(3,9),(1,13),(0,2),(7,10)]),
  (13,15,.pairs [(7,10),(5,6),(1,9),(3,12),(0,2)]),
  (15,18,.ref 0),
  (18,15,.pairs [(5,6),(3,9),(1,13),(0,2),(7,10)])]
theorem good160 : Safe q160 := by
  have u : known p160 := by
    unfold p160
    apply knows good89
    exact emptyKnown
  exact proved (n:=19) (T:=t160) u (by decide +kernel)
def q161 : Goals := [294912,584,9344,15,240,8738,33825]
def p161 : List Goals := [q66]
def t161 : List Entry := [(0,5,.pairs [(15,18),(1,2),(3,6),(7,10)]),
  (1,5,.pairs [(15,18),(0,2),(3,6),(7,10)]),
  (2,3,.pairs [(15,18),(0,5),(4,6),(1,9),(7,10)]),
  (3,6,.pairs [(15,18),(0,2),(5,10),(7,13),(1,9)]),
  (4,5,.pairs [(15,18),(3,6),(0,1),(7,10)]),
  (5,15,.pairs [(4,6),(3,9),(1,13),(0,2),(7,10)]),
  (6,5,.pairs [(3,9),(15,18),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(15,18),(3,6),(0,1)]),
  (9,5,.pairs [(3,6),(15,18),(0,1),(7,10)]),
  (10,5,.pairs [(7,13),(15,18),(3,6),(0,1)]),
  (13,5,.pairs [(7,10),(15,18),(3,6),(0,1)]),
  (15,18,.ref 0),
  (18,15,.pairs [(3,6),(0,1),(4,5),(9,13),(7,10)])]
theorem good161 : Safe q161 := by
  have u : known p161 := by
    unfold p161
    apply knows good66
    exact emptyKnown
  exact proved (n:=19) (T:=t161) u (by decide +kernel)
def q162 : Goals := [294912,4168,8226,9344,15,240,33825]
def p162 : List Goals := [q69]
def t162 : List Entry := [(0,5,.pairs [(15,18),(1,2),(3,6),(7,10)]),
  (1,5,.pairs [(15,18),(0,2),(3,6),(7,10)]),
  (2,1,.pairs [(15,18),(0,5),(4,6),(3,12),(7,10)]),
  (3,1,.pairs [(6,12),(15,18),(4,5),(0,10),(7,13)]),
  (4,5,.pairs [(15,18),(3,6),(0,1),(7,10)]),
  (5,13,.pairs [(15,18),(0,10),(1,2),(4,6),(3,12)]),
  (6,5,.pairs [(3,12),(15,18),(0,1),(7,10)]),
  (7,5,.pairs [(10,13),(15,18),(3,6),(0,1)]),
  (10,5,.pairs [(7,13),(15,18),(3,6),(0,1)]),
  (12,3,.pairs [(15,18),(0,5),(1,13),(7,10),(4,6)]),
  (13,5,.pairs [(7,10),(15,18),(3,6),(0,1)]),
  (15,18,.ref 0),
  (18,15,.pairs [(3,6),(0,2),(4,5),(1,13),(7,10)])]
theorem good162 : Safe q162 := by
  have u : known p162 := by
    unfold p162
    apply knows good69
    exact emptyKnown
  exact proved (n:=19) (T:=t162) u (by decide +kernel)
def q163 : Goals := [272,18432,294912,584,15,240,3840,33825]
def p163 : List Goals := [q105,q104]
def t163 : List Entry := [(0,15,.pairs [(4,8),(11,14),(9,10),(3,6),(1,2),(5,7)]),
  (1,3,.pairs [(4,8),(11,14),(9,10),(15,18),(0,5),(6,7)]),
  (2,3,.pairs [(4,8),(11,14),(9,10),(15,18),(0,5),(6,7)]),
  (3,6,.pairs [(4,8),(11,14),(9,10),(15,18),(0,5),(1,2)]),
  (4,8,.pairs [(11,14),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (5,4,.pairs [(11,14),(15,18),(0,10),(8,9),(3,6),(1,2)]),
  (6,4,.pairs [(3,9),(11,14),(8,10),(15,18),(0,5),(1,2)]),
  (7,4,.pairs [(11,14),(15,18),(3,6),(0,1),(5,10),(8,9)]),
  (8,4,.pairs [(11,14),(9,10),(3,6),(15,18),(0,5),(1,2)]),
  (9,8,.pairs [(3,6),(11,14),(15,18),(0,1),(5,10),(4,7)]),
  (10,8,.pairs [(11,14),(15,18),(0,5),(1,2),(4,6),(3,9)]),
  (11,14,.ref 0),
  (14,11,.pairs [(4,8),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (15,18,.ref 1),
  (18,15,.pairs [(4,8),(11,14),(9,10),(3,6),(5,7),(0,1)])]
theorem good163 : Safe q163 := by
  have u : known p163 := by
    unfold p163
    apply knows good105
    apply knows good104
    exact emptyKnown
  exact proved (n:=19) (T:=t163) u (by decide +kernel)
def q164 : Goals := [1152,18432,546,4368,53248,15,240,3840,4680,33825]
def p164 : List Goals := [q133,q114,q129,q113,q116,q106,q115,q135,q112,q102,q143,q111,q103,q117,q110]
def t164 : List Entry := [(0,10,.ref 0),
  (1,5,.ref 1),
  (2,10,.ref 2),
  (3,12,.ref 3),
  (4,12,.ref 4),
  (5,7,.ref 5),
  (6,12,.ref 6),
  (7,10,.ref 7),
  (8,11,.ref 8),
  (9,11,.ref 9),
  (10,7,.ref 10),
  (11,14,.ref 11),
  (12,14,.ref 12),
  (14,11,.ref 13),
  (15,14,.ref 14)]
theorem good164 : Safe q164 := by
  have u : known p164 := by
    unfold p164
    apply knows good133
    apply knows good114
    apply knows good129
    apply knows good113
    apply knows good116
    apply knows good106
    apply knows good115
    apply knows good135
    apply knows good112
    apply knows good102
    apply knows good143
    apply knows good111
    apply knows good103
    apply knows good117
    apply knows good110
    exact emptyKnown
  exact proved (n:=16) (T:=t164) u (by decide +kernel)
def q165 : Goals := [4112,18432,294912,3584,15,240,4680,33825]
def p165 : List Goals := [q121,q122]
def t165 : List Entry := [(0,15,.pairs [(4,12),(11,14),(9,10),(3,6),(1,2),(5,7)]),
  (1,11,.pairs [(4,12),(15,18),(0,2),(5,10),(6,7),(3,9)]),
  (2,11,.pairs [(4,12),(15,18),(0,1),(5,10),(6,7),(3,9)]),
  (3,12,.pairs [(11,14),(9,10),(15,18),(0,5),(1,2),(4,6)]),
  (4,12,.pairs [(11,14),(9,10),(15,18),(0,5),(6,7),(1,2)]),
  (5,10,.pairs [(4,12),(6,7),(3,9),(11,14),(15,18),(0,1)]),
  (6,4,.pairs [(11,14),(9,10),(3,12),(15,18),(0,5),(1,2)]),
  (7,4,.pairs [(11,14),(9,10),(15,18),(0,5),(1,2),(3,6)]),
  (9,11,.pairs [(4,12),(3,6),(5,7),(15,18),(0,10),(1,2)]),
  (10,11,.pairs [(4,12),(15,18),(0,5),(6,7),(3,9),(1,2)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(9,10),(3,6),(15,18),(0,5),(1,2)]),
  (14,11,.pairs [(4,12),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (15,18,.ref 1),
  (18,15,.pairs [(4,12),(11,14),(9,10),(3,6),(5,7),(0,1)])]
theorem good165 : Safe q165 := by
  have u : known p165 := by
    unfold p165
    apply knows good121
    apply knows good122
    exact emptyKnown
  exact proved (n:=19) (T:=t165) u (by decide +kernel)
def q166 : Goals := [8448,18432,4368,9344,15,240,3840,4680,8738]
def p166 : List Goals := [q124,q125]
def t166 : List Entry := [(0,8,.pairs [(11,14),(1,2),(5,9),(4,6),(3,12),(7,10)]),
  (1,13,.pairs [(11,14),(0,2),(8,9),(4,12),(3,6),(5,7)]),
  (2,8,.pairs [(11,14),(0,1),(5,9),(4,6),(3,12),(7,10)]),
  (3,8,.pairs [(11,14),(0,1),(6,12),(4,5),(9,13),(7,10)]),
  (4,8,.pairs [(11,14),(5,6),(3,9),(1,13),(0,2),(7,10)]),
  (5,13,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6),(0,1)]),
  (6,8,.pairs [(11,14),(4,5),(3,9),(1,13),(0,2),(7,10)]),
  (7,13,.pairs [(11,14),(4,5),(8,12),(9,10),(3,6),(0,1)]),
  (8,13,.pairs [(4,12),(11,14),(9,10),(3,6),(5,7),(0,1)]),
  (9,8,.pairs [(11,14),(3,6),(0,2),(4,5),(1,13),(7,10)]),
  (10,13,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7),(0,1)]),
  (11,14,.ref 0),
  (12,8,.pairs [(11,14),(3,6),(0,1),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(11,14),(4,5),(1,9),(0,2),(3,6)]),
  (14,11,.ref 1)]
theorem good166 : Safe q166 := by
  have u : known p166 := by
    unfold p166
    apply knows good124
    apply knows good125
    exact emptyKnown
  exact proved (n:=15) (T:=t166) u (by decide +kernel)
def q167 : Goals := [18432,14,4368,9344,270592,240,3840,4680,8738]
def p167 : List Goals := [q99,q100]
def t167 : List Entry := [(1,13,.pairs [(2,3),(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (2,8,.pairs [(1,3),(11,14),(6,12),(4,5),(9,13),(7,10)]),
  (3,9,.pairs [(1,2),(11,14),(4,8),(13,18),(7,10),(5,6)]),
  (4,8,.pairs [(11,14),(1,2),(5,6),(9,13),(7,10),(3,12)]),
  (5,13,.pairs [(11,14),(1,2),(4,7),(8,12),(9,10),(3,6)]),
  (6,9,.pairs [(11,14),(1,2),(4,5),(8,12),(13,18),(7,10)]),
  (7,13,.pairs [(11,14),(1,2),(4,5),(8,12),(9,10),(3,6)]),
  (8,13,.pairs [(4,12),(11,14),(9,10),(3,6),(1,2),(5,7)]),
  (9,8,.pairs [(11,14),(1,2),(5,13),(7,10),(4,6),(3,12)]),
  (10,13,.pairs [(11,14),(8,9),(4,12),(3,6),(1,2),(5,7)]),
  (11,14,.ref 0),
  (12,8,.pairs [(11,14),(1,2),(3,6),(4,5),(9,13),(7,10)]),
  (13,8,.pairs [(7,10),(11,14),(1,2),(5,9),(4,6),(3,12)]),
  (14,11,.ref 1),
  (18,8,.pairs [(11,14),(1,2),(5,9),(4,6),(3,12),(7,10)])]
theorem good167 : Safe q167 := by
  have u : known p167 := by
    unfold p167
    apply knows good99
    apply knows good100
    exact emptyKnown
  exact proved (n:=19) (T:=t167) u (by decide +kernel)
def q168 : Goals := [18432,1057,4368,9344,28672,15,240,3840,4680,8738]
def p168 : List Goals := [q134,q132,q131,q128,q141,q140,q139,q137,q145,q146,q101,q109,q104,q110,q126]
def t168 : List Entry := [(0,10,.ref 0),
  (1,13,.ref 1),
  (2,10,.ref 2),
  (3,12,.ref 3),
  (4,12,.ref 4),
  (5,10,.ref 5),
  (6,12,.ref 6),
  (7,10,.ref 7),
  (8,12,.ref 8),
  (9,10,.ref 9),
  (10,13,.ref 10),
  (11,14,.ref 11),
  (12,13,.ref 12),
  (13,14,.ref 13),
  (14,11,.ref 14)]
theorem good168 : Safe q168 := by
  have u : known p168 := by
    unfold p168
    apply knows good134
    apply knows good132
    apply knows good131
    apply knows good128
    apply knows good141
    apply knows good140
    apply knows good139
    apply knows good137
    apply knows good145
    apply knows good146
    apply knows good101
    apply knows good109
    apply knows good104
    apply knows good110
    apply knows good126
    exact emptyKnown
  exact proved (n:=15) (T:=t168) u (by decide +kernel)
def q169 : Goals := [18432,294912,7,4368,4672,240,3840,33825]
def p169 : List Goals := [q147,q127]
def t169 : List Entry := [(0,15,.pairs [(1,2),(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (1,0,.pairs [(11,14),(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(11,14),(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,12,.pairs [(11,14),(15,18),(0,1),(5,10),(6,7),(8,9)]),
  (5,4,.pairs [(11,14),(15,18),(0,10),(1,2),(8,9),(6,12)]),
  (6,12,.pairs [(11,14),(15,18),(0,1),(5,10),(4,7),(8,9)]),
  (7,4,.pairs [(11,14),(15,18),(0,1),(5,10),(8,9),(6,12)]),
  (8,11,.pairs [(4,12),(6,9),(5,7),(15,18),(0,10),(1,2)]),
  (9,11,.pairs [(6,12),(4,8),(5,7),(15,18),(0,10),(1,2)]),
  (10,11,.pairs [(15,18),(0,5),(1,2),(4,7),(8,12),(6,9)]),
  (11,14,.ref 0),
  (12,4,.pairs [(6,9),(11,14),(8,10),(15,18),(0,5),(1,2)]),
  (14,11,.pairs [(15,18),(0,1),(5,10),(4,7),(8,12),(6,9)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(0,1),(8,10),(4,12),(6,9),(5,7)])]
theorem good169 : Safe q169 := by
  have u : known p169 := by
    unfold p169
    apply knows good147
    apply knows good127
    exact emptyKnown
  exact proved (n:=19) (T:=t169) u (by decide +kernel)
def q170 : Goals := [18432,294912,11,4368,240,3840,4680,33825]
def p170 : List Goals := [q149,q130]
def t170 : List Entry := [(0,15,.pairs [(1,3),(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (1,0,.pairs [(11,14),(15,18),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(11,14),(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(11,14),(15,18),(0,1),(5,10),(6,7),(3,9)]),
  (5,15,.pairs [(11,14),(0,1),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(11,14),(15,18),(0,1),(5,10),(8,9),(3,6)]),
  (8,11,.pairs [(4,12),(15,18),(0,1),(5,10),(6,7),(3,9)]),
  (9,11,.pairs [(15,18),(0,1),(5,10),(4,7),(8,12),(3,6)]),
  (10,11,.pairs [(15,18),(0,5),(1,3),(4,7),(8,12),(6,9)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(15,18),(0,1),(5,10),(8,9),(3,6)]),
  (14,11,.pairs [(15,18),(0,1),(5,10),(4,6),(8,12),(3,9)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(0,1),(8,9),(4,12),(3,6),(5,7)])]
theorem good170 : Safe q170 := by
  have u : known p170 := by
    unfold p170
    apply knows good149
    apply knows good130
    exact emptyKnown
  exact proved (n:=19) (T:=t170) u (by decide +kernel)
def q171 : Goals := [18432,294912,13,4368,240,3840,4680,33825]
def p171 : List Goals := [q151,q132]
def t171 : List Entry := [(0,15,.pairs [(2,3),(11,14),(8,10),(4,12),(6,9),(5,7)]),
  (2,0,.pairs [(11,14),(15,18),(8,9),(4,12),(3,6),(5,7)]),
  (3,0,.pairs [(11,14),(15,18),(8,10),(4,12),(6,9),(5,7)]),
  (4,8,.pairs [(11,14),(15,18),(0,2),(5,10),(6,7),(3,9)]),
  (5,15,.pairs [(11,14),(0,2),(4,7),(8,12),(9,10),(3,6)]),
  (6,3,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (7,4,.pairs [(11,14),(15,18),(0,2),(5,10),(8,9),(3,6)]),
  (8,11,.pairs [(4,12),(15,18),(0,2),(5,10),(6,7),(3,9)]),
  (9,11,.pairs [(15,18),(0,2),(5,10),(4,7),(8,12),(3,6)]),
  (10,11,.pairs [(15,18),(0,5),(2,3),(4,7),(8,12),(6,9)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(15,18),(0,2),(5,10),(8,9),(3,6)]),
  (14,11,.pairs [(15,18),(0,2),(5,10),(4,6),(8,12),(3,9)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(0,2),(8,9),(4,12),(3,6),(5,7)])]
theorem good171 : Safe q171 := by
  have u : known p171 := by
    unfold p171
    apply knows good151
    apply knows good132
    exact emptyKnown
  exact proved (n:=19) (T:=t171) u (by decide +kernel)
def q172 : Goals := [18432,294912,112,4368,15,3840,4680,33825]
def p172 : List Goals := [q153,q136]
def t172 : List Entry := [(0,15,.pairs [(11,14),(1,2),(4,5),(8,12),(9,10),(3,6)]),
  (1,0,.pairs [(11,14),(15,18),(4,5),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(11,14),(15,18),(4,5),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(11,14),(15,18),(0,1),(5,10),(8,9),(4,12)]),
  (4,5,.pairs [(8,12),(11,14),(9,10),(3,6),(15,18),(0,1)]),
  (5,4,.pairs [(11,14),(15,18),(0,10),(8,9),(1,2),(3,6)]),
  (6,4,.pairs [(11,14),(15,18),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(11,14),(9,10),(15,18),(0,5),(1,2),(3,6)]),
  (9,11,.pairs [(15,18),(4,5),(0,10),(8,12),(3,6),(1,2)]),
  (10,11,.pairs [(15,18),(0,5),(4,6),(8,12),(3,9),(1,2)]),
  (11,14,.ref 0),
  (12,4,.pairs [(11,14),(15,18),(3,6),(0,1),(5,10),(8,9)]),
  (14,11,.pairs [(15,18),(4,5),(0,10),(8,12),(1,2),(3,6)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(4,5),(8,12),(9,10),(3,6),(0,1)])]
theorem good172 : Safe q172 := by
  have u : known p172 := by
    unfold p172
    apply knows good153
    apply knows good136
    exact emptyKnown
  exact proved (n:=19) (T:=t172) u (by decide +kernel)
def q173 : Goals := [18432,294912,176,4368,4616,15,3840,33825]
def p173 : List Goals := [q155,q138]
def t173 : List Entry := [(0,15,.pairs [(11,14),(1,2),(5,7),(8,10),(4,12),(3,9)]),
  (1,3,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (2,3,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(0,5)]),
  (3,12,.pairs [(11,14),(15,18),(0,1),(5,10),(4,7),(8,9)]),
  (4,12,.pairs [(5,7),(11,14),(15,18),(0,10),(8,9),(1,2)]),
  (5,4,.pairs [(11,14),(15,18),(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(11,14),(15,18),(0,5),(1,2),(8,9),(3,12)]),
  (8,4,.pairs [(11,14),(9,10),(3,12),(15,18),(0,5),(1,2)]),
  (9,11,.pairs [(3,12),(4,8),(5,7),(15,18),(0,10),(1,2)]),
  (10,11,.pairs [(15,18),(0,5),(4,7),(8,12),(3,9),(1,2)]),
  (11,14,.ref 0),
  (12,4,.pairs [(3,9),(11,14),(8,10),(15,18),(0,5),(1,2)]),
  (14,11,.pairs [(15,18),(4,5),(0,10),(8,12),(3,9),(1,2)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(5,7),(8,10),(4,12),(3,9),(0,1)])]
theorem good173 : Safe q173 := by
  have u : known p173 := by
    unfold p173
    apply knows good155
    apply knows good138
    exact emptyKnown
  exact proved (n:=19) (T:=t173) u (by decide +kernel)
def q174 : Goals := [18432,294912,208,4368,33793,15,3840,4680]
def p174 : List Goals := [q98,q157,q108]
def t174 : List Entry := [(0,15,.pairs [(11,14),(1,2),(4,7),(8,12),(9,10),(3,6)]),
  (1,0,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(3,6)]),
  (2,0,.pairs [(11,14),(15,18),(4,7),(8,12),(9,10),(3,6)]),
  (3,6,.pairs [(11,14),(15,18),(0,10),(1,2),(8,9),(4,12)]),
  (4,8,.pairs [(6,7),(11,14),(15,18),(0,10),(1,2),(3,9)]),
  (6,4,.pairs [(11,14),(15,18),(0,10),(8,9),(3,12),(1,2)]),
  (7,4,.pairs [(11,14),(15,18),(0,10),(8,9),(1,2),(3,6)]),
  (8,11,.pairs [(4,12),(6,7),(3,9),(15,18),(0,10),(1,2)]),
  (9,11,.pairs [(15,18),(0,10),(1,2),(4,7),(8,12),(3,6)]),
  (10,15,.ref 0),
  (11,14,.ref 1),
  (12,4,.pairs [(11,14),(15,18),(0,10),(8,9),(3,6),(1,2)]),
  (14,11,.pairs [(15,18),(0,10),(1,2),(4,6),(8,12),(3,9)]),
  (15,18,.ref 2),
  (18,15,.pairs [(11,14),(4,7),(8,12),(9,10),(3,6),(0,1)])]
theorem good174 : Safe q174 := by
  have u : known p174 := by
    unfold p174
    apply knows good98
    apply knows good157
    apply knows good108
    exact emptyKnown
  exact proved (n:=19) (T:=t174) u (by decide +kernel)
def q175 : Goals := [18432,294912,224,9344,15,4680,8738,33825,61440]
def p175 : List Goals := [q159,q160,q142]
def t175 : List Entry := [(0,15,.pairs [(11,14),(1,2),(5,6),(9,13),(7,10),(3,12)]),
  (1,5,.pairs [(11,14),(15,18),(12,13),(7,10),(0,2),(3,6)]),
  (2,15,.pairs [(11,14),(0,1),(5,6),(9,13),(7,10),(3,12)]),
  (3,15,.pairs [(11,14),(0,2),(5,6),(9,12),(1,13),(7,10)]),
  (5,15,.pairs [(6,7),(10,13),(1,9),(3,12),(0,2),(11,14)]),
  (6,5,.pairs [(11,14),(15,18),(12,13),(3,9),(7,10),(0,1)]),
  (7,13,.pairs [(5,6),(11,14),(15,18),(0,10),(1,2),(3,9)]),
  (9,5,.pairs [(11,14),(15,18),(12,13),(3,6),(7,10),(0,1)]),
  (10,15,.pairs [(7,13),(5,6),(1,9),(3,12),(0,2),(11,14)]),
  (11,14,.ref 0),
  (12,15,.pairs [(11,14),(5,6),(3,9),(1,13),(0,2),(7,10)]),
  (13,15,.pairs [(7,10),(5,6),(1,9),(3,12),(0,2),(11,14)]),
  (14,11,.ref 1),
  (15,18,.ref 2),
  (18,15,.pairs [(11,14),(5,6),(3,9),(1,13),(0,2),(7,10)])]
theorem good175 : Safe q175 := by
  have u : known p175 := by
    unfold p175
    apply knows good159
    apply knows good160
    apply knows good142
    exact emptyKnown
  exact proved (n:=19) (T:=t175) u (by decide +kernel)
def q176 : Goals := [18432,294912,2816,4368,32801,15,240,4680]
def p176 : List Goals := [q98,q107,q101]
def t176 : List Entry := [(0,15,.pairs [(11,14),(8,9),(4,12),(3,6),(1,2),(5,7)]),
  (1,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7),(15,18)]),
  (2,0,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7),(15,18)]),
  (3,9,.pairs [(11,14),(15,18),(0,5),(1,2),(4,6),(8,12)]),
  (4,8,.pairs [(11,14),(15,18),(0,5),(6,7),(1,2),(3,9)]),
  (5,15,.ref 0),
  (6,4,.pairs [(11,14),(8,9),(3,12),(15,18),(0,5),(1,2)]),
  (7,4,.pairs [(11,14),(8,9),(15,18),(0,5),(1,2),(3,6)]),
  (8,11,.pairs [(4,12),(15,18),(0,5),(6,7),(3,9),(1,2)]),
  (9,11,.pairs [(15,18),(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (11,14,.ref 1),
  (12,8,.pairs [(11,14),(15,18),(0,5),(1,2),(4,6),(3,9)]),
  (14,11,.pairs [(15,18),(0,5),(1,2),(4,6),(8,12),(3,9)]),
  (15,18,.ref 2),
  (18,15,.pairs [(11,14),(8,9),(4,12),(3,6),(5,7),(0,1)])]
theorem good176 : Safe q176 := by
  have u : known p176 := by
    unfold p176
    apply knows good98
    apply knows good107
    apply knows good101
    exact emptyKnown
  exact proved (n:=19) (T:=t176) u (by decide +kernel)
def q177 : Goals := [18432,294912,3328,4168,4368,15,240,33825]
def p177 : List Goals := [q120,q144]
def t177 : List Entry := [(0,15,.pairs [(11,14),(8,10),(4,12),(3,6),(1,2),(5,7)]),
  (1,3,.pairs [(11,14),(8,10),(4,12),(15,18),(0,5),(6,7)]),
  (2,3,.pairs [(11,14),(8,10),(4,12),(15,18),(0,5),(6,7)]),
  (3,12,.pairs [(11,14),(8,10),(15,18),(0,5),(1,2),(4,6)]),
  (4,8,.pairs [(11,14),(15,18),(5,6),(0,10),(3,12),(1,2)]),
  (5,10,.pairs [(11,14),(15,18),(4,7),(8,12),(3,6),(0,1)]),
  (6,12,.pairs [(11,14),(8,10),(15,18),(0,5),(4,7),(1,2)]),
  (7,4,.pairs [(11,14),(8,10),(15,18),(0,5),(1,2),(3,6)]),
  (8,11,.pairs [(4,12),(3,6),(5,7),(15,18),(0,10),(1,2)]),
  (10,11,.pairs [(15,18),(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (11,14,.ref 0),
  (12,8,.pairs [(3,6),(11,14),(15,18),(0,1),(5,10),(4,7)]),
  (14,11,.pairs [(15,18),(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (15,18,.ref 1),
  (18,15,.pairs [(11,14),(8,10),(4,12),(3,6),(5,7),(0,1)])]
theorem good177 : Safe q177 := by
  have u : known p177 := by
    unfold p177
    apply knows good120
    apply knows good144
    exact emptyKnown
  exact proved (n:=19) (T:=t177) u (by decide +kernel)
def q178 : Goals := [294912,1792,4368,9344,270592,15,240,4680,8738,33825]
def p178 : List Goals := [q152,q151,q150,q148,q159,q158,q156,q154,q121,q162,q123,q161,q119,q109,q124]
def t178 : List Entry := [(0,10,.ref 0),
  (1,13,.ref 1),
  (2,8,.ref 2),
  (3,8,.ref 3),
  (4,8,.ref 4),
  (5,10,.ref 5),
  (6,8,.ref 6),
  (7,10,.ref 7),
  (8,13,.ref 8),
  (9,8,.ref 9),
  (10,8,.ref 10),
  (12,8,.ref 11),
  (13,8,.ref 12),
  (15,18,.ref 13),
  (18,15,.ref 14)]
theorem good178 : Safe q178 := by
  have u : known p178 := by
    unfold p178
    apply knows good152
    apply knows good151
    apply knows good150
    apply knows good148
    apply knows good159
    apply knows good158
    apply knows good156
    apply knows good154
    apply knows good121
    apply knows good162
    apply knows good123
    apply knows good161
    apply knows good119
    apply knows good109
    apply knows good124
    exact emptyKnown
  exact proved (n:=19) (T:=t178) u (by decide +kernel)
def q179 : Goals := [294912,4368,9344,45056,270592,15,240,4680,8738,33825]
def p179 : List Goals := [q118,q126,q125]
def t179 : List Entry := [(0,13,.pairs [(15,18),(5,10),(1,2),(4,6),(8,12),(3,9)]),
  (1,13,.pairs [(15,18),(0,2),(5,10),(4,6),(8,12),(3,9)]),
  (2,13,.pairs [(15,18),(0,1),(5,10),(4,6),(8,12),(3,9)]),
  (3,13,.pairs [(15,18),(0,1),(5,10),(4,7),(8,12),(6,9)]),
  (4,13,.pairs [(8,12),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (5,13,.pairs [(15,18),(0,10),(1,2),(4,6),(8,12),(3,9)]),
  (6,13,.pairs [(15,18),(4,5),(0,10),(8,12),(3,9),(1,2)]),
  (7,13,.pairs [(15,18),(4,5),(0,10),(8,12),(1,2),(3,6)]),
  (8,13,.pairs [(4,12),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (9,13,.pairs [(15,18),(0,5),(1,2),(4,7),(8,12),(3,6)]),
  (10,13,.pairs [(15,18),(0,5),(1,2),(4,6),(8,12),(3,9)]),
  (12,13,.pairs [(4,8),(15,18),(5,6),(3,9),(0,10),(1,2)]),
  (13,15,.ref 0),
  (15,18,.ref 1),
  (18,15,.ref 2)]
theorem good179 : Safe q179 := by
  have u : known p179 := by
    unfold p179
    apply knows good118
    apply knows good126
    apply knows good125
    exact emptyKnown
  exact proved (n:=19) (T:=t179) u (by decide +kernel)
def q180 : Goals := [18432,294912,4368,9344,270592,15,240,3840,4680,8738,33825,61440]
def p180 : List Goals := [q167,q171,q170,q169,q175,q174,q173,q172,q165,q177,q176,q178,q163,q164,q179,q168,q166]
def t180 : List Entry := [(0,15,.ref 0),
  (1,13,.ref 1),
  (2,13,.ref 2),
  (3,13,.ref 3),
  (4,8,.ref 4),
  (5,13,.ref 5),
  (6,13,.ref 6),
  (7,13,.ref 7),
  (8,13,.ref 8),
  (9,13,.ref 9),
  (10,13,.ref 10),
  (11,14,.ref 11),
  (12,13,.ref 12),
  (13,18,.ref 13),
  (14,11,.ref 14),
  (15,18,.ref 15),
  (18,15,.ref 16)]
theorem good180 : Safe q180 := by
  have u : known p180 := by
    unfold p180
    apply knows good167
    apply knows good171
    apply knows good170
    apply knows good169
    apply knows good175
    apply knows good174
    apply knows good173
    apply knows good172
    apply knows good165
    apply knows good177
    apply knows good176
    apply knows good178
    apply knows good163
    apply knows good164
    apply knows good179
    apply knows good168
    apply knows good166
    exact emptyKnown
  exact proved (n:=19) (T:=t180) u (by decide +kernel)
#print axioms good180
end Outside.Core4
