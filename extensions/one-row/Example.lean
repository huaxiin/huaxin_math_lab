import Characterization
open Relay Relay.Mark
namespace StripBook.Higher.Jagged

def masks10 : List Nat := [30,480,7680,122880,1966080,31457280,503316480,8053063680,128849018880,2061584302080,67650,1082400,17318400,277094400,4433510400,70936166400,1134978662400,9360,149760,2396160,38338560,613416960,9814671360,157034741760,35791394,572662304,9162596864,146601549824,71582788,1145324608,18325193728,293203099648,143165576,2290649216,36650387456,586406199296,286331152,4581298432,73300774912,1172812398592,69,265,36,584,4228,546,559240,69904]
def exampleData : List Family := [masks10.map edge]

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
theorem instance10 (w : All exampleData) : J 10 :=
  relax (by decide +kernel : easier (cap 10) (lookup exampleData 0) = true)
    (found exampleData w 0)

theorem exampleDefense (w : All exampleData) : RealDefense 21 :=
  singleRow (m:=10) (n:=10) (by decide) (by decide) (instance10 w) (instance10 w) (by decide)

#print axioms instance10
#print axioms exampleDefense
end StripBook.Higher.Jagged

