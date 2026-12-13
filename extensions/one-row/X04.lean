import X03
open Relay Relay.Mark
namespace StripBook.Higher.Jagged.Sharp
def g800 : Family := [[5,8],[4,10],[3,11,15]]
theorem w800 : Wins g800 := branching (S:=[g782,g784,g792,g797]) (c:=[0,0,0,4,266,520,0,0,517,0,260,771,0,0,0,771,0]) (by decide +kernel) (push w782 (push w784 (push w792 (push w797 emptyBook))))
def g801 : Family := [[5,8],[4,10,13],[3,11]]
theorem w801 : Wins g801 := branching (S:=[g607,g688,g793,g795,g797]) (c:=[0,0,0,11,259,520,0,0,517,0,771,3,0,1027,0,0,0]) (by decide +kernel) (push w607 (push w688 (push w793 (push w795 (push w797 emptyBook)))))
def g802 : Family := [[2,3,4],[5,8],[2,12],[4,10,13],[3,11,15]]
theorem w802 : Wins g802 := branching (S:=[g785,g787,g789,g794,g796,g798,g799,g800,g801]) (c:=[0,0,12,258,514,776,0,0,773,0,1026,1282,1538,1794,0,2050,0]) (by decide +kernel) (push w785 (push w787 (push w789 (push w794 (push w796 (push w798 (push w799 (push w800 (push w801 emptyBook)))))))))
def g803 : Family := [[2,3,4],[4,12],[13,14,15]]
theorem w803 : Wins g803 := branching (S:=[g0,g779,g10,g12,g14]) (c:=[0,0,4,4,268,0,0,0,0,0,0,0,4,516,772,1028,0]) (by decide +kernel) (push w0 (push w779 (push w10 (push w12 (push w14 emptyBook)))))
def g804 : Family := [[2,3,4],[11,16],[4,12,16],[13,14,15,16]]
theorem w804 : Wins g804 := branching (S:=[g726,g580,g728,g730,g803]) (c:=[0,0,16,272,528,0,0,0,0,0,0,784,784,784,784,784,1035]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w803 emptyBook)))))
def g805 : Family := [[2,3,4],[5,7,8],[2,7,12],[4,7,10,13],[3,7,15]]
theorem w805 : Wins g805 := branching (S:=[g726,g580,g728,g730,g798]) (c:=[0,0,7,263,519,775,0,1026,775,0,775,0,775,775,0,775,0]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w798 emptyBook)))))
def g806 : Family := [[2,3,4],[4,8],[13,14,15]]
theorem w806 : Wins g806 := branching (S:=[g0,g779,g10,g12,g14]) (c:=[0,0,4,4,264,0,0,0,4,0,0,0,0,516,772,1028,0]) (by decide +kernel) (push w0 (push w779 (push w10 (push w12 (push w14 emptyBook)))))
def g807 : Family := [[2,3,4],[11,16],[4,8,16],[13,14,15,16]]
theorem w807 : Wins g807 := branching (S:=[g726,g580,g728,g730,g806]) (c:=[0,0,16,272,528,0,0,0,784,0,0,784,0,784,784,784,1035]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w806 emptyBook)))))
def g808 : Family := [[2,3,4],[4,8,12]]
theorem w808 : Wins g808 := branching (S:=[[],g457]) (c:=[0,0,4,4,258,0,0,0,4,0,0,0,4,0,0,0,0]) (by decide +kernel) (push noGoals (push w457 emptyBook))
def g809 : Family := [[2,3,4],[4,8,12],[14,15]]
theorem w809 : Wins g809 := branching (S:=[g10,g458,g808]) (c:=[0,0,4,4,258,0,0,0,4,0,0,0,4,0,527,526,0]) (by decide +kernel) (push w10 (push w458 (push w808 emptyBook)))
def g810 : Family := [[2,3,4],[11,16],[4,8,12,16],[14,15,16]]
theorem w810 : Wins g810 := branching (S:=[g726,g580,g728,g730,g809]) (c:=[0,0,16,272,528,0,0,0,784,0,0,784,784,0,784,784,1035]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w809 emptyBook)))))
def g811 : Family := [[2,3,4],[5,7,8],[2,7,12],[4,7,10,13],[3,7,11,15]]
theorem w811 : Wins g811 := branching (S:=[g726,g580,g728,g730,g799]) (c:=[0,0,7,263,519,775,0,1026,775,0,775,775,775,775,0,775,0]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w799 emptyBook)))))
def g812 : Family := [[2,3,4],[4,8,12],[13,14]]
theorem w812 : Wins g812 := branching (S:=[g14,g460,g808]) (c:=[0,0,4,4,258,0,0,0,4,0,0,0,4,526,525,0,0]) (by decide +kernel) (push w14 (push w460 (push w808 emptyBook)))
def g813 : Family := [[2,3,4],[11,16],[4,8,12,16],[13,14,16]]
theorem w813 : Wins g813 := branching (S:=[g726,g580,g728,g730,g812]) (c:=[0,0,16,272,528,0,0,0,784,0,0,784,784,784,784,0,1035]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w812 emptyBook)))))
def g814 : Family := [[5,7,8],[7,12],[13,14,15]]
theorem w814 : Wins g814 := branching (S:=[g0,g327,g10,g12,g14]) (c:=[0,0,0,0,0,7,0,268,7,0,0,0,7,519,775,1031,0]) (by decide +kernel) (push w0 (push w327 (push w10 (push w12 (push w14 emptyBook)))))
def g815 : Family := [[5,8],[14,15]]
theorem w815 : Wins g815 := branching (S:=[g10,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w262 emptyBook))
def g816 : Family := [[5,8],[13,15]]
theorem w816 : Wins g816 := branching (S:=[g12,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,271,0,269,0]) (by decide +kernel) (push w12 (push w262 emptyBook))
def g817 : Family := [[5,8],[13,14]]
theorem w817 : Wins g817 := branching (S:=[g14,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w262 emptyBook))
def g818 : Family := [[5,8],[2,12],[13,14,15]]
theorem w818 : Wins g818 := branching (S:=[g327,g290,g815,g816,g817]) (c:=[0,0,12,0,0,264,0,0,261,0,0,0,2,514,770,1026,0]) (by decide +kernel) (push w327 (push w290 (push w815 (push w816 (push w817 emptyBook)))))
def g819 : Family := [[5,7],[2,7,12],[13,14,15]]
theorem w819 : Wins g819 := branching (S:=[g0,g290,g10,g12,g14]) (c:=[0,0,7,0,0,7,0,261,0,0,0,0,7,519,775,1031,0]) (by decide +kernel) (push w0 (push w290 (push w10 (push w12 (push w14 emptyBook)))))
def g820 : Family := [[5,7,8],[2,7],[13,14,15]]
theorem w820 : Wins g820 := branching (S:=[g0,g327,g10,g12,g14]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,0,519,775,1031,0]) (by decide +kernel) (push w0 (push w327 (push w10 (push w12 (push w14 emptyBook)))))
def g821 : Family := [[5,7,8],[2,7,12],[14,15]]
theorem w821 : Wins g821 := branching (S:=[g10,g815,g284]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,7,0,527,526,0]) (by decide +kernel) (push w10 (push w815 (push w284 emptyBook)))
def g822 : Family := [[5,7,8],[2,7,12],[13,15]]
theorem w822 : Wins g822 := branching (S:=[g12,g816,g284]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,7,527,0,525,0]) (by decide +kernel) (push w12 (push w816 (push w284 emptyBook)))
def g823 : Family := [[5,7,8],[2,7,12],[13,14]]
theorem w823 : Wins g823 := branching (S:=[g14,g817,g284]) (c:=[0,0,7,0,0,7,0,258,7,0,0,0,7,526,525,0,0]) (by decide +kernel) (push w14 (push w817 (push w284 emptyBook)))
def g824 : Family := [[2,3,4],[5,7,8],[2,7,12],[4,7,10,13],[4,8,12],[13,14,15]]
theorem w824 : Wins g824 := branching (S:=[g814,g630,g780,g731,g818,g819,g820,g821,g822,g823]) (c:=[0,0,4,260,519,775,0,1028,1284,0,260,0,1540,1796,2052,2308,0]) (by decide +kernel) (push w814 (push w630 (push w780 (push w731 (push w818 (push w819 (push w820 (push w821 (push w822 (push w823 emptyBook))))))))))
def g825 : Family := [[2,3,4],[5,7,8],[2,7,12],[4,7,10,13],[3,7,11,15],[11,16],[4,8,12,16],[13,14,15,16]]
theorem w825 : Wins g825 := branching (S:=[g778,g584,g781,g732,g802,g804,g805,g807,g810,g811,g813,g824]) (c:=[0,0,7,263,519,775,0,1040,1287,0,775,1552,1799,2055,2320,2567,2827]) (by decide +kernel) (push w778 (push w584 (push w781 (push w732 (push w802 (push w804 (push w805 (push w807 (push w810 (push w811 (push w813 (push w824 emptyBook))))))))))))
def g826 : Family := [[5,8],[11,16]]
theorem w826 : Wins g826 := branching (S:=[g464,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,272,0,0,0,0,267]) (by decide +kernel) (push w464 (push w262 emptyBook))
def g827 : Family := [[5,6,8],[6,11,16]]
theorem w827 : Wins g827 := branching (S:=[[],g464]) (c:=[0,0,0,0,0,6,261,0,6,0,0,6,0,0,0,0,6]) (by decide +kernel) (push noGoals (push w464 emptyBook))
def g828 : Family := [[5,6,8],[6,11,16],[14,15,16]]
theorem w828 : Wins g828 := branching (S:=[g5,g262,g33,g10]) (c:=[0,0,0,0,0,6,272,0,6,0,0,6,0,0,528,528,774]) (by decide +kernel) (push w5 (push w262 (push w33 (push w10 emptyBook))))
def g829 : Family := [[5,6,8],[10,13],[6,11,16],[13,14,15,16]]
theorem w829 : Wins g829 := branching (S:=[g202,g826,g827,g828,g568]) (c:=[0,0,0,0,0,6,269,0,6,0,525,6,0,778,525,525,1030]) (by decide +kernel) (push w202 (push w826 (push w827 (push w828 (push w568 emptyBook)))))
def g830 : Family := [[5,8],[4,10,13],[13,14,15]]
theorem w830 : Wins g830 := branching (S:=[g262,g39,g815]) (c:=[0,0,0,0,13,264,0,0,261,0,13,0,0,516,13,13,0]) (by decide +kernel) (push w262 (push w39 (push w815 emptyBook)))
def g831 : Family := [[5,8],[4,10,13],[11,16],[13,14,15,16]]
theorem w831 : Wins g831 := branching (S:=[g826,g465,g607,g797,g830]) (c:=[0,0,0,0,13,264,0,0,261,0,13,528,0,784,528,528,1035]) (by decide +kernel) (push w826 (push w465 (push w607 (push w797 (push w830 emptyBook)))))
def g832 : Family := [[5,6],[4,10,13],[6,11,16],[13,14,15,16]]
theorem w832 : Wins g832 := branching (S:=[g202,g31,g465,g32,g138,g36,g38,g39]) (c:=[0,0,0,0,6,262,517,0,0,0,774,262,0,1030,1286,1542,1798]) (by decide +kernel) (push w202 (push w31 (push w465 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g833 : Family := [[5,6,8],[3,11,15],[6,11,16],[13,14,15,16]]
theorem w833 : Wins g833 := branching (S:=[g30,g745,g28,g751,g746,g747,g198,g749]) (c:=[0,0,0,11,0,262,523,0,262,0,0,774,0,1030,1286,1547,1798]) (by decide +kernel) (push w30 (push w745 (push w28 (push w751 (push w746 (push w747 (push w198 (push w749 emptyBook))))))))
def g834 : Family := [[5,6,8],[4,10,13],[6,16],[13,14,15,16]]
theorem w834 : Wins g834 := branching (S:=[g202,g31,g607,g32,g138,g36,g38,g39]) (c:=[0,0,0,0,6,262,528,0,262,0,774,0,0,1030,1286,1542,1798]) (by decide +kernel) (push w202 (push w31 (push w607 (push w32 (push w138 (push w36 (push w38 (push w39 emptyBook))))))))
def g835 : Family := [[3,15],[14,15,16]]
theorem w835 : Wins g835 := branching (S:=[[],g37]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,0,0,15,259,15]) (by decide +kernel) (push noGoals (push w37 emptyBook))
def g836 : Family := [[5,6,8],[3,11,15],[6,11,16],[14,15,16]]
theorem w836 : Wins g836 := branching (S:=[g34,g746,g596,g835,g827,g318,g759]) (c:=[0,0,0,11,0,262,523,0,262,0,0,774,0,0,1039,1291,1542]) (by decide +kernel) (push w34 (push w746 (push w596 (push w835 (push w827 (push w318 (push w759 emptyBook)))))))
def g837 : Family := [[5,6,8],[4,10]]
theorem w837 : Wins g837 := branching (S:=[g33,g523,g262,g195]) (c:=[0,0,0,0,10,260,516,0,772,0,4,0,0,0,0,0,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 emptyBook))))
def g838 : Family := [[4,10,13],[13,15]]
theorem w838 : Wins g838 := branching (S:=[[],g93]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,271,0,13,0]) (by decide +kernel) (push noGoals (push w93 emptyBook))
def g839 : Family := [[5,6,8],[4,10,13],[6,11,16],[13,15,16]]
theorem w839 : Wins g839 := branching (S:=[g827,g36,g607,g837,g838]) (c:=[0,0,0,0,13,262,528,0,262,0,13,262,0,784,0,13,1030]) (by decide +kernel) (push w827 (push w36 (push w607 (push w837 (push w838 emptyBook)))))
def g840 : Family := [[4,10,13],[13,14]]
theorem w840 : Wins g840 := branching (S:=[[],g93]) (c:=[0,0,0,0,13,0,0,0,0,0,13,0,0,270,13,0,0]) (by decide +kernel) (push noGoals (push w93 emptyBook))
def g841 : Family := [[5,6,8],[4,10,13],[6,11,16],[13,14,16]]
theorem w841 : Wins g841 := branching (S:=[g827,g38,g607,g837,g840]) (c:=[0,0,0,0,13,262,528,0,262,0,13,262,0,784,13,0,1030]) (by decide +kernel) (push w827 (push w38 (push w607 (push w837 (push w840 emptyBook)))))
def g842 : Family := [[4,10],[14,15]]
theorem w842 : Wins g842 := branching (S:=[g10,g93]) (c:=[0,0,0,0,10,0,0,0,0,0,4,0,0,0,271,270,0]) (by decide +kernel) (push w10 (push w93 emptyBook))
def g843 : Family := [[5,6,8],[4,10,13],[6,11],[13,14,15]]
theorem w843 : Wins g843 := branching (S:=[g568,g39,g830,g328,g842,g838,g840]) (c:=[0,0,0,0,6,262,523,0,262,0,774,262,0,1030,1286,1542,0]) (by decide +kernel) (push w568 (push w39 (push w830 (push w328 (push w842 (push w838 (push w840 emptyBook)))))))
def g844 : Family := [[3,4],[5,6,8],[4,10,13],[3,11,15],[6,11,16],[13,14,15,16]]
theorem w844 : Wins g844 := branching (S:=[g558,g829,g466,g831,g832,g833,g834,g836,g839,g841,g843]) (c:=[0,0,0,4,259,515,771,0,1027,0,1284,1539,0,1796,2051,2307,2563]) (by decide +kernel) (push w558 (push w829 (push w466 (push w831 (push w832 (push w833 (push w834 (push w836 (push w839 (push w841 (push w843 emptyBook)))))))))))
def g845 : Family := [[5,6],[3,11,15]]
theorem w845 : Wins g845 := branching (S:=[g91,g733,g195]) (c:=[0,0,0,5,0,262,261,0,0,0,0,515,0,0,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w195 emptyBook)))
def g846 : Family := [[5,6],[10,13],[3,11,15]]
theorem w846 : Wins g846 := branching (S:=[g562,g788,g845,g689]) (c:=[0,0,0,5,0,262,261,0,0,0,525,771,0,522,0,771,0]) (by decide +kernel) (push w562 (push w788 (push w845 (push w689 emptyBook))))
def g847 : Family := [[3,15]]
theorem w847 : Wins g847 := branching (S:=[[]]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,3,0]) (by decide +kernel) (push noGoals emptyBook)
def g848 : Family := [[3,11,15],[11,16]]
theorem w848 : Wins g848 := branching (S:=[[],g847]) (c:=[0,0,0,11,0,0,0,0,0,0,0,272,0,0,0,11,11]) (by decide +kernel) (push noGoals (push w847 emptyBook))
def g849 : Family := [[3,11,15],[6,11,16]]
theorem w849 : Wins g849 := branching (S:=[[],g482]) (c:=[0,0,0,11,0,0,11,0,0,0,0,259,0,0,0,11,11]) (by decide +kernel) (push noGoals (push w482 emptyBook))
def g850 : Family := [[5,6,8],[3,11,15],[6,11,16],[8,12,16]]
theorem w850 : Wins g850 := branching (S:=[g566,g735,g848,g734,g736,g849,g741]) (c:=[0,0,0,11,0,262,520,0,774,0,0,1030,1288,0,0,11,1542]) (by decide +kernel) (push w566 (push w735 (push w848 (push w734 (push w736 (push w849 (push w741 emptyBook)))))))
def g851 : Family := [[5,6,8],[3,15]]
theorem w851 : Wins g851 := branching (S:=[g33,g523,g262,g195]) (c:=[0,0,0,15,0,259,515,0,771,0,0,0,0,0,0,3,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 emptyBook))))
def g852 : Family := [[5,6,8],[10,13],[3,15]]
theorem w852 : Wins g852 := branching (S:=[g687,g648,g688,g689,g851]) (c:=[0,0,0,15,0,259,515,0,771,0,1037,0,0,1034,0,3,0]) (by decide +kernel) (push w687 (push w648 (push w688 (push w689 (push w851 emptyBook)))))
def g853 : Family := [[5,6,8],[3,11,15]]
theorem w853 : Wins g853 := branching (S:=[g33,g733]) (c:=[0,0,0,11,0,262,261,0,261,0,0,3,0,0,0,3,0]) (by decide +kernel) (push w33 (push w733 emptyBook))
def g854 : Family := [[5,6,8],[10,13],[3,11,15]]
theorem w854 : Wins g854 := branching (S:=[g572,g788,g853,g687]) (c:=[0,0,0,10,0,262,261,0,261,0,525,771,0,522,0,771,0]) (by decide +kernel) (push w572 (push w788 (push w853 (push w687 emptyBook))))
def g855 : Family := [[6,8],[3,11,15]]
theorem w855 : Wins g855 := branching (S:=[g91,g733,g523]) (c:=[0,0,0,6,0,0,264,0,262,0,0,515,0,0,0,515,0]) (by decide +kernel) (push w91 (push w733 (push w523 emptyBook)))
def g856 : Family := [[5,6,8],[3,11]]
theorem w856 : Wins g856 := branching (S:=[g33,g523,g262,g195]) (c:=[0,0,0,11,0,259,515,0,771,0,0,3,0,0,0,0,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 emptyBook))))
def g857 : Family := [[3,11],[8,12]]
theorem w857 : Wins g857 := branching (S:=[g457,g738]) (c:=[0,0,0,11,0,0,0,0,268,0,0,3,264,0,0,0,0]) (by decide +kernel) (push w457 (push w738 emptyBook))
def g858 : Family := [[3,11,15],[8,12],[14,15]]
theorem w858 : Wins g858 := branching (S:=[g457,g759,g857]) (c:=[0,0,0,15,0,0,0,0,268,0,0,15,264,0,15,526,0]) (by decide +kernel) (push w457 (push w759 (push w857 emptyBook)))
def g859 : Family := [[5,6,8],[3,11,15],[6,11,16],[8,12,16],[14,15,16]]
theorem w859 : Wins g859 := branching (S:=[g572,g855,g784,g845,g851,g853,g856,g858]) (c:=[0,0,0,16,0,272,528,0,784,0,0,1040,1296,0,1296,1552,1798]) (by decide +kernel) (push w572 (push w855 (push w784 (push w845 (push w851 (push w853 (push w856 (push w858 emptyBook))))))))
def g860 : Family := [[5,6,8],[10,13],[3,11]]
theorem w860 : Wins g860 := branching (S:=[g687,g648,g688,g689,g856]) (c:=[0,0,0,11,0,259,515,0,771,0,1037,3,0,1034,0,0,0]) (by decide +kernel) (push w687 (push w648 (push w688 (push w689 (push w856 emptyBook)))))
def g861 : Family := [[11,15],[8,12]]
theorem w861 : Wins g861 := branching (S:=[g91,g457]) (c:=[0,0,0,0,0,0,0,0,12,0,0,271,8,0,0,267,0]) (by decide +kernel) (push w91 (push w457 emptyBook))
def g862 : Family := [[10,13],[3,11,15],[13,14,15]]
theorem w862 : Wins g862 := branching (S:=[g91,g733,g847,g759,g738]) (c:=[0,0,0,13,0,0,0,0,0,0,269,525,0,778,269,1037,0]) (by decide +kernel) (push w91 (push w733 (push w847 (push w759 (push w738 emptyBook)))))
def g863 : Family := [[3,15],[8,12]]
theorem w863 : Wins g863 := branching (S:=[g457,g847]) (c:=[0,0,0,15,0,0,0,0,268,0,0,0,264,0,0,3,0]) (by decide +kernel) (push w457 (push w847 emptyBook))
def g864 : Family := [[10,13],[3,11,15],[8,12],[13,14,15]]
theorem w864 : Wins g864 := branching (S:=[g861,g862,g741,g863,g858,g857]) (c:=[0,0,0,13,0,0,0,0,268,0,525,781,264,1034,525,1293,0]) (by decide +kernel) (push w861 (push w862 (push w741 (push w863 (push w858 (push w857 emptyBook))))))
def g865 : Family := [[5,6,8],[10,13],[3,11,15],[6,11,16],[8,12,16],[13,14,15,16]]
theorem w865 : Wins g865 := branching (S:=[g569,g742,g789,g846,g850,g852,g854,g859,g860,g864]) (c:=[0,0,0,11,0,262,528,0,784,0,1037,1296,1552,1802,1552,2064,2310]) (by decide +kernel) (push w569 (push w742 (push w789 (push w846 (push w850 (push w852 (push w854 (push w859 (push w860 (push w864 emptyBook))))))))))
def g866 : Family := [[3,11,15],[11,16],[13,14,15,16]]
theorem w866 : Wins g866 := branching (S:=[g3,g847,g5,g6,g7,g0]) (c:=[0,0,0,11,0,0,0,0,0,0,0,272,0,523,779,1035,1291]) (by decide +kernel) (push w3 (push w847 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g867 : Family := [[5,6],[3,11,15],[6,11,16],[13,14,15,16]]
theorem w867 : Wins g867 := branching (S:=[g106,g745,g866,g751,g746,g747,g748,g749]) (c:=[0,0,0,6,0,262,517,0,0,0,0,774,0,1030,1286,1542,1798]) (by decide +kernel) (push w106 (push w745 (push w866 (push w751 (push w746 (push w747 (push w748 (push w749 emptyBook))))))))
def g868 : Family := [[2,12],[11,15],[13,14,15,16]]
theorem w868 : Wins g868 := branching (S:=[g106,g137,g288]) (c:=[0,0,12,0,0,0,0,0,0,0,0,271,2,271,271,523,271]) (by decide +kernel) (push w106 (push w137 (push w288 emptyBook)))
def g869 : Family := [[2,12],[3,11,15],[13,14,15,16]]
theorem w869 : Wins g869 := branching (S:=[g745,g137,g748]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,271,271,514,271]) (by decide +kernel) (push w745 (push w137 (push w748 emptyBook)))
def g870 : Family := [[2,12],[3,15]]
theorem w870 : Wins g870 := branching (S:=[g847,g137]) (c:=[0,0,12,271,0,0,0,0,0,0,0,0,2,0,0,259,0]) (by decide +kernel) (push w847 (push w137 emptyBook))
def g871 : Family := [[2,12],[3,11,15],[11,16],[13,14,15,16]]
theorem w871 : Wins g871 := branching (S:=[g866,g190,g870,g149,g286,g288,g290]) (c:=[0,0,12,267,0,0,0,0,0,0,0,528,2,779,1035,1291,1547]) (by decide +kernel) (push w866 (push w190 (push w870 (push w149 (push w286 (push w288 (push w290 emptyBook)))))))
def g872 : Family := [[2,12],[3,15],[13,14,15,16]]
theorem w872 : Wins g872 := branching (S:=[g751,g137,g288]) (c:=[0,0,12,271,0,0,0,0,0,0,0,0,2,271,271,515,271]) (by decide +kernel) (push w751 (push w137 (push w288 emptyBook)))
def g873 : Family := [[2,12],[3,11,15],[14,15,16]]
theorem w873 : Wins g873 := branching (S:=[g746,g137,g758]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,0,271,514,271]) (by decide +kernel) (push w746 (push w137 (push w758 emptyBook)))
def g874 : Family := [[3,11],[13,16]]
theorem w874 : Wins g874 := branching (S:=[g112,g738]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,272,0,0,269]) (by decide +kernel) (push w112 (push w738 emptyBook))
def g875 : Family := [[2,12],[3,11,15],[13,15,16]]
theorem w875 : Wins g875 := branching (S:=[g747,g137,g874]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,271,0,514,271]) (by decide +kernel) (push w747 (push w137 (push w874 emptyBook)))
def g876 : Family := [[3,11],[13,14]]
theorem w876 : Wins g876 := branching (S:=[g14,g738]) (c:=[0,0,0,11,0,0,0,0,0,0,0,3,0,270,269,0,0]) (by decide +kernel) (push w14 (push w738 emptyBook))
def g877 : Family := [[2,12],[3,11],[13,14,16]]
theorem w877 : Wins g877 := branching (S:=[g748,g288,g758,g874,g876]) (c:=[0,0,12,267,0,0,0,0,0,0,0,259,2,514,770,0,1026]) (by decide +kernel) (push w748 (push w288 (push w758 (push w874 (push w876 emptyBook)))))
def g878 : Family := [[2,12],[3,11,15],[13,14,15]]
theorem w878 : Wins g878 := branching (S:=[g749,g137,g876]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,271,271,514,0]) (by decide +kernel) (push w749 (push w137 (push w876 emptyBook)))
def g879 : Family := [[5,6],[2,12],[3,11,15],[6,11,16],[13,14,15,16]]
theorem w879 : Wins g879 := branching (S:=[g867,g868,g869,g871,g872,g873,g875,g877,g878]) (c:=[0,0,12,262,0,518,773,0,0,0,0,1030,2,1286,1542,1798,2054]) (by decide +kernel) (push w867 (push w868 (push w869 (push w871 (push w872 (push w873 (push w875 (push w877 (push w878 emptyBook)))))))))
def g880 : Family := [[5,6,8],[2,12],[13,14,15,16]]
theorem w880 : Wins g880 := branching (S:=[g30,g603,g28,g194,g34,g197,g198,g199]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,1026,1282,1538,1794]) (by decide +kernel) (push w30 (push w603 (push w28 (push w194 (push w34 (push w197 (push w198 (push w199 emptyBook))))))))
def g881 : Family := [[5,8],[2,12],[13,14,15,16]]
theorem w881 : Wins g881 := branching (S:=[g28,g190,g596,g321,g325,g327]) (c:=[0,0,12,0,0,264,0,0,261,0,0,0,2,514,770,1026,1282]) (by decide +kernel) (push w28 (push w190 (push w596 (push w321 (push w325 (push w327 emptyBook))))))
def g882 : Family := [[6,8],[13,14,16]]
theorem w882 : Wins g882 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,262,518,0,774]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g883 : Family := [[5,6,8],[13,16]]
theorem w883 : Wins g883 := branching (S:=[g112,g33]) (c:=[0,0,0,0,0,6,5,0,5,0,0,0,0,272,0,0,269]) (by decide +kernel) (push w112 (push w33 emptyBook))
def g884 : Family := [[5,6,8],[2,12],[13,14,16]]
theorem w884 : Wins g884 := branching (S:=[g198,g882,g325,g616,g318,g883,g633]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,1026,1282,0,1538]) (by decide +kernel) (push w198 (push w882 (push w325 (push w616 (push w318 (push w883 (push w633 emptyBook)))))))
def g885 : Family := [[5,6,8],[2,12],[3,11,15],[6,11,16],[13,14,15,16]]
theorem w885 : Wins g885 := branching (S:=[g833,g880,g869,g881,g872,g873,g875,g884,g878]) (c:=[0,0,12,267,0,518,779,0,518,0,0,1030,2,1286,1542,1803,2054]) (by decide +kernel) (push w833 (push w880 (push w869 (push w881 (push w872 (push w873 (push w875 (push w884 (push w878 emptyBook)))))))))
def g886 : Family := [[3,15],[12,16]]
theorem w886 : Wins g886 := branching (S:=[g564,g847]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,272,0,0,3,268]) (by decide +kernel) (push w564 (push w847 emptyBook))
def g887 : Family := [[3,15],[13,14,15]]
theorem w887 : Wins g887 := branching (S:=[[],g14]) (c:=[0,0,0,15,0,0,0,0,0,0,0,0,0,15,15,259,0]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g888 : Family := [[4,10,13],[3,15],[4,12,16],[13,14,15,16]]
theorem w888 : Wins g888 := branching (S:=[g587,g886,g751,g835,g600,g887]) (c:=[0,0,0,15,269,0,0,0,0,0,516,0,516,772,15,1027,1284]) (by decide +kernel) (push w587 (push w886 (push w751 (push w835 (push w600 (push w887 emptyBook))))))
def g889 : Family := [[5,6,8],[4,13]]
theorem w889 : Wins g889 := branching (S:=[g33,g523,g262,g195]) (c:=[0,0,0,0,13,260,516,0,772,0,0,0,0,4,0,0,0]) (by decide +kernel) (push w33 (push w523 (push w262 (push w195 emptyBook))))
def g890 : Family := [[6,8],[4,13]]
theorem w890 : Wins g890 := branching (S:=[g523,g121]) (c:=[0,0,0,0,13,0,264,0,262,0,0,0,0,4,0,0,0]) (by decide +kernel) (push w523 (push w121 emptyBook))
def g891 : Family := [[5,6],[4,13]]
theorem w891 : Wins g891 := branching (S:=[g195,g121]) (c:=[0,0,0,0,13,262,261,0,0,0,0,0,0,4,0,0,0]) (by decide +kernel) (push w195 (push w121 emptyBook))
def g892 : Family := [[5,6,8],[4,13],[3,15]]
theorem w892 : Wins g892 := branching (S:=[g889,g851,g890,g795,g891]) (c:=[0,0,0,15,269,515,771,0,1027,0,0,0,0,260,0,3,0]) (by decide +kernel) (push w889 (push w851 (push w890 (push w795 (push w891 emptyBook)))))
def g893 : Family := [[5,6,8],[4,10,13]]
theorem w893 : Wins g893 := branching (S:=[g33,g92]) (c:=[0,0,0,0,10,262,261,0,261,0,4,0,0,4,0,0,0]) (by decide +kernel) (push w33 (push w92 emptyBook))
def g894 : Family := [[6,8],[4,10,13]]
theorem w894 : Wins g894 := branching (S:=[g117,g92,g523]) (c:=[0,0,0,0,6,0,264,0,262,0,516,0,0,516,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w523 emptyBook)))
def g895 : Family := [[5,6],[4,10,13]]
theorem w895 : Wins g895 := branching (S:=[g117,g92,g195]) (c:=[0,0,0,0,5,262,261,0,0,0,516,0,0,516,0,0,0]) (by decide +kernel) (push w117 (push w92 (push w195 emptyBook)))
def g896 : Family := [[5,6,8],[4,10,13],[3,15]]
theorem w896 : Wins g896 := branching (S:=[g893,g687,g894,g607,g895,g889,g837]) (c:=[0,0,0,15,259,515,771,0,1027,0,1283,0,0,1539,0,3,0]) (by decide +kernel) (push w893 (push w687 (push w894 (push w607 (push w895 (push w889 (push w837 emptyBook)))))))
def g897 : Family := [[6,8],[4,10]]
theorem w897 : Wins g897 := branching (S:=[g523,g93]) (c:=[0,0,0,0,10,0,264,0,262,0,4,0,0,0,0,0,0]) (by decide +kernel) (push w523 (push w93 emptyBook))
def g898 : Family := [[5,6],[4,10]]
theorem w898 : Wins g898 := branching (S:=[g195,g93]) (c:=[0,0,0,0,10,262,261,0,0,0,4,0,0,0,0,0,0]) (by decide +kernel) (push w195 (push w93 emptyBook))
def g899 : Family := [[5,6,8],[4,10],[3,15]]
theorem w899 : Wins g899 := branching (S:=[g837,g851,g897,g797,g898]) (c:=[0,0,0,15,266,515,771,0,1027,0,260,0,0,0,0,3,0]) (by decide +kernel) (push w837 (push w851 (push w897 (push w797 (push w898 emptyBook)))))
def g900 : Family := [[4,10],[4,8,12]]
theorem w900 : Wins g900 := branching (S:=[g457,[]]) (c:=[0,0,0,0,10,0,0,0,260,0,260,0,260,0,0,0,0]) (by decide +kernel) (push w457 (push noGoals emptyBook))
def g901 : Family := [[4,10,13],[4,8,12],[13,14]]
theorem w901 : Wins g901 := branching (S:=[g457,g14,g22,g900]) (c:=[0,0,0,0,13,0,0,0,260,0,525,0,260,782,525,0,0]) (by decide +kernel) (push w457 (push w14 (push w22 (push w900 emptyBook))))
def g902 : Family := [[5,6,8],[4,10,13],[6,16],[4,8,12,16],[13,14,16]]
theorem w902 : Wins g902 := branching (S:=[g687,g592,g607,g895,g889,g893,g837,g901]) (c:=[0,0,0,0,16,262,528,0,784,0,1040,0,1296,1552,1296,0,1798]) (by decide +kernel) (push w687 (push w592 (push w607 (push w895 (push w889 (push w893 (push w837 (push w901 emptyBook))))))))
def g903 : Family := [[4,10,13],[3,15],[4,8,12],[13,14,15]]
theorem w903 : Wins g903 := branching (S:=[g593,g863,g887,g900,g901]) (c:=[0,0,0,15,269,0,0,0,516,0,516,0,516,783,15,1027,0]) (by decide +kernel) (push w593 (push w863 (push w887 (push w900 (push w901 emptyBook)))))
def g904 : Family := [[5,6,8],[4,10,13],[3,15],[6,16],[4,8,12,16],[13,14,15,16]]
theorem w904 : Wins g904 := branching (S:=[g609,g852,g756,g798,g888,g892,g896,g899,g902,g903]) (c:=[0,0,0,15,272,518,784,0,1030,0,1296,0,1552,1808,1552,2051,2310]) (by decide +kernel) (push w609 (push w852 (push w756 (push w798 (push w888 (push w892 (push w896 (push w899 (push w902 (push w903 emptyBook))))))))))
def g905 : Family := [[5,6],[4,10,13],[3,11,15]]
theorem w905 : Wins g905 := branching (S:=[g786,g788,g791,g845,g895]) (c:=[0,0,0,5,261,518,517,0,0,0,772,1027,0,772,0,1027,0]) (by decide +kernel) (push w786 (push w788 (push w791 (push w845 (push w895 emptyBook)))))
def g906 : Family := [[5,6,8],[4,10],[3,11,15]]
theorem w906 : Wins g906 := branching (S:=[g572,g853,g855,g784,g845,g837]) (c:=[0,0,0,4,266,516,772,0,1028,0,260,1283,0,0,0,1283,0]) (by decide +kernel) (push w572 (push w853 (push w855 (push w784 (push w845 (push w837 emptyBook))))))
def g907 : Family := [[5,6,8],[4,10,13],[3,11,15]]
theorem w907 : Wins g907 := branching (S:=[g893,g853,g791]) (c:=[0,0,0,11,266,518,517,0,517,0,260,3,0,260,0,3,0]) (by decide +kernel) (push w893 (push w853 (push w791 emptyBook)))
def g908 : Family := [[5,6,8],[4,10,13],[3,11]]
theorem w908 : Wins g908 := branching (S:=[g893,g687,g894,g607,g895,g889,g837]) (c:=[0,0,0,11,259,515,771,0,1027,0,1283,3,0,1539,0,0,0]) (by decide +kernel) (push w893 (push w687 (push w894 (push w607 (push w895 (push w889 (push w837 emptyBook)))))))
def g909 : Family := [[3,11,15],[13,15]]
theorem w909 : Wins g909 := branching (S:=[[],g738]) (c:=[0,0,0,15,0,0,0,0,0,0,0,15,0,15,0,269,0]) (by decide +kernel) (push noGoals (push w738 emptyBook))
def g910 : Family := [[5,6,8],[3,11,15],[6,11],[13,14,15]]
theorem w910 : Wins g910 := branching (S:=[g199,g749,g327,g887,g759,g909,g633]) (c:=[0,0,0,11,0,262,523,0,262,0,0,774,0,1030,1286,1547,0]) (by decide +kernel) (push w199 (push w749 (push w327 (push w887 (push w759 (push w909 (push w633 emptyBook)))))))
def g911 : Family := [[5,6,8],[4,10,13],[3,11,15],[6,11,16],[4,8,16],[13,14,15,16]]
theorem w911 : Wins g911 := branching (S:=[g610,g854,g757,g799,g905,g833,g896,g906,g907,g908,g910]) (c:=[0,0,0,11,272,518,784,0,1040,0,1284,1552,0,1808,2064,2320,2564]) (by decide +kernel) (push w610 (push w854 (push w757 (push w799 (push w905 (push w833 (push w896 (push w906 (push w907 (push w908 (push w910 emptyBook)))))))))))
def g912 : Family := [[5,6,8],[2,12],[14,15,16]]
theorem w912 : Wins g912 := branching (S:=[g34,g611,g596,g315,g317,g318,g319]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,0,1026,1282,1538]) (by decide +kernel) (push w34 (push w611 (push w596 (push w315 (push w317 (push w318 (push w319 emptyBook)))))))
def g913 : Family := [[5,8],[15,16]]
theorem w913 : Wins g913 := branching (S:=[g35,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,0,0,272,271]) (by decide +kernel) (push w35 (push w262 emptyBook))
def g914 : Family := [[5,8],[14,16]]
theorem w914 : Wins g914 := branching (S:=[g37,g262]) (c:=[0,0,0,0,0,8,0,0,5,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w262 emptyBook))
def g915 : Family := [[5,8],[2,12],[14,15,16]]
theorem w915 : Wins g915 := branching (S:=[g596,g149,g913,g914,g815]) (c:=[0,0,12,0,0,264,0,0,261,0,0,0,2,0,514,770,1026]) (by decide +kernel) (push w596 (push w149 (push w913 (push w914 (push w815 emptyBook)))))
def g916 : Family := [[2,12],[14,16]]
theorem w916 : Wins g916 := branching (S:=[g37,g137]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,0,272,0,270]) (by decide +kernel) (push w37 (push w137 emptyBook))
def g917 : Family := [[2,12],[3,15],[14,15,16]]
theorem w917 : Wins g917 := branching (S:=[g835,g137,g916]) (c:=[0,0,12,271,0,0,0,0,0,0,0,0,2,0,271,515,271]) (by decide +kernel) (push w835 (push w137 (push w916 emptyBook)))
def g918 : Family := [[5,6,8],[2,12],[6,11,16]]
theorem w918 : Wins g918 := branching (S:=[g827,g137,g826]) (c:=[0,0,12,0,0,262,514,0,262,0,0,262,2,0,0,0,262]) (by decide +kernel) (push w827 (push w137 (push w826 emptyBook)))
def g919 : Family := [[6,8],[14,16]]
theorem w919 : Wins g919 := branching (S:=[g37,g523]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w523 emptyBook))
def g920 : Family := [[5,6],[14,16]]
theorem w920 : Wins g920 := branching (S:=[g37,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,0,272,0,270]) (by decide +kernel) (push w37 (push w195 emptyBook))
def g921 : Family := [[5,6,8],[2,12],[14,16]]
theorem w921 : Wins g921 := branching (S:=[g318,g919,g914,g920,g690]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,0,1040,0,1038]) (by decide +kernel) (push w318 (push w919 (push w914 (push w920 (push w690 emptyBook)))))
def g922 : Family := [[2,12],[3,11]]
theorem w922 : Wins g922 := branching (S:=[g738,g137]) (c:=[0,0,12,267,0,0,0,0,0,0,0,259,2,0,0,0,0]) (by decide +kernel) (push w738 (push w137 emptyBook))
def g923 : Family := [[2,12],[3,11,15],[14,15]]
theorem w923 : Wins g923 := branching (S:=[g759,g137,g922]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,0,271,526,0]) (by decide +kernel) (push w759 (push w137 (push w922 emptyBook)))
def g924 : Family := [[5,6,8],[2,12],[3,11,15],[6,11,16],[14,15,16]]
theorem w924 : Wins g924 := branching (S:=[g836,g912,g873,g915,g917,g918,g921,g923]) (c:=[0,0,12,267,0,518,779,0,518,0,0,1030,2,0,1295,1547,1798]) (by decide +kernel) (push w836 (push w912 (push w873 (push w915 (push w917 (push w918 (push w921 (push w923 emptyBook))))))))
def g925 : Family := [[5,8],[4,8,12,16]]
theorem w925 : Wins g925 := branching (S:=[[],g599]) (c:=[0,0,0,0,8,8,0,0,261,0,0,0,8,0,0,0,8]) (by decide +kernel) (push noGoals (push w599 emptyBook))
def g926 : Family := [[3,11,15],[4,12,16]]
theorem w926 : Wins g926 := branching (S:=[g599,g733]) (c:=[0,0,0,11,268,0,0,0,0,0,0,3,260,0,0,3,260]) (by decide +kernel) (push w599 (push w733 emptyBook))
def g927 : Family := [[3,15],[4,8,12,16]]
theorem w927 : Wins g927 := branching (S:=[g591,g585,g599,g752,g22]) (c:=[0,0,0,15,259,0,0,0,515,0,0,0,771,0,0,3,1027]) (by decide +kernel) (push w591 (push w585 (push w599 (push w752 (push w22 emptyBook)))))
def g928 : Family := [[3,11,15],[4,8,16]]
theorem w928 : Wins g928 := branching (S:=[g752,g733]) (c:=[0,0,0,11,264,0,0,0,260,0,0,3,0,0,0,3,260]) (by decide +kernel) (push w752 (push w733 emptyBook))
def g929 : Family := [[5,6,8],[3,11,15],[6,11,16],[4,8,12,16]]
theorem w929 : Wins g929 := branching (S:=[g604,g735,g753,g925,g926,g927,g928,g761]) (c:=[0,0,0,11,262,518,779,0,1030,0,0,1286,1542,0,0,11,1798]) (by decide +kernel) (push w604 (push w735 (push w753 (push w925 (push w926 (push w927 (push w928 (push w761 emptyBook))))))))
def g930 : Family := [[4,10,13],[3,11,15],[4,8,12],[13,15]]
theorem w930 : Wins g930 := branching (S:=[g593,g741,g909,g761,g900,g764]) (c:=[0,0,0,15,269,0,0,0,516,0,781,15,516,1039,0,1293,0]) (by decide +kernel) (push w593 (push w741 (push w909 (push w761 (push w900 (push w764 emptyBook))))))
def g931 : Family := [[5,6,8],[4,10,13],[3,11,15],[6,11,16],[4,8,12,16],[13,15,16]]
theorem w931 : Wins g931 := branching (S:=[g615,g854,g762,g799,g905,g929,g896,g907,g906,g908,g930]) (c:=[0,0,0,11,272,518,784,0,1040,0,1293,1552,1808,2064,0,2320,2566]) (by decide +kernel) (push w615 (push w854 (push w762 (push w799 (push w905 (push w929 (push w896 (push w907 (push w906 (push w908 (push w930 emptyBook)))))))))))
def g932 : Family := [[5,8],[4,10,13],[4,8,12,16],[13,14,16]]
theorem w932 : Wins g932 := branching (S:=[g119,g38,g600,g925,g914,g840]) (c:=[0,0,0,0,8,264,0,0,517,0,781,0,264,1028,781,0,1288]) (by decide +kernel) (push w119 (push w38 (push w600 (push w925 (push w914 (push w840 emptyBook))))))
def g933 : Family := [[5,6],[4,10,13],[3,11]]
theorem w933 : Wins g933 := branching (S:=[g895,g689,g793,g891,g898]) (c:=[0,0,0,11,259,518,517,0,0,0,771,3,0,1027,0,0,0]) (by decide +kernel) (push w895 (push w689 (push w793 (push w891 (push w898 emptyBook)))))
def g934 : Family := [[6,8],[4,8,12,16]]
theorem w934 : Wins g934 := branching (S:=[[],g599]) (c:=[0,0,0,0,8,0,8,0,262,0,0,0,8,0,0,0,8]) (by decide +kernel) (push noGoals (push w599 emptyBook))
def g935 : Family := [[5,6,8],[4,13],[4,8,12,16],[13,14,16]]
theorem w935 : Wins g935 := branching (S:=[g566,g934,g925,g616,g198,g318,g604,g614]) (c:=[0,0,0,0,13,269,525,0,772,0,0,0,1028,1284,1549,0,1805]) (by decide +kernel) (push w566 (push w934 (push w925 (push w616 (push w198 (push w318 (push w604 (push w614 emptyBook))))))))
def g936 : Family := [[5,6,8],[4,10],[3,11]]
theorem w936 : Wins g936 := branching (S:=[g837,g856,g897,g797,g898]) (c:=[0,0,0,11,266,515,771,0,1027,0,260,3,0,0,0,0,0]) (by decide +kernel) (push w837 (push w856 (push w897 (push w797 (push w898 emptyBook)))))
def g937 : Family := [[5,6,8],[8,12]]
theorem w937 : Wins g937 := branching (S:=[[],g195]) (c:=[0,0,0,0,0,8,8,0,268,0,0,0,8,0,0,0,0]) (by decide +kernel) (push noGoals (push w195 emptyBook))
def g938 : Family := [[5,6],[13,14]]
theorem w938 : Wins g938 := branching (S:=[g14,g195]) (c:=[0,0,0,0,0,6,5,0,0,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w195 emptyBook))
def g939 : Family := [[5,6,8],[4,10],[4,8,12]]
theorem w939 : Wins g939 := branching (S:=[g937,g523,g262,g195,g33]) (c:=[0,0,0,0,10,260,516,0,772,0,1028,0,1028,0,0,0,0]) (by decide +kernel) (push w937 (push w523 (push w262 (push w195 (push w33 emptyBook)))))
def g940 : Family := [[5,6,8],[4,10,13],[4,8,12],[13,14]]
theorem w940 : Wins g940 := branching (S:=[g937,g840,g938,g614,g633,g939]) (c:=[0,0,0,0,13,264,264,0,516,0,781,0,1028,1294,781,0,0]) (by decide +kernel) (push w937 (push w840 (push w938 (push w614 (push w633 (push w939 emptyBook))))))
def g941 : Family := [[5,6,8],[4,10,13],[3,11],[6,11,16],[4,8,12,16],[13,14,16]]
theorem w941 : Wins g941 := branching (S:=[g617,g860,g765,g932,g933,g935,g902,g908,g936,g940]) (c:=[0,0,0,11,272,518,779,0,1040,0,1291,1539,1808,2064,1808,0,2315]) (by decide +kernel) (push w617 (push w860 (push w765 (push w932 (push w933 (push w935 (push w902 (push w908 (push w936 (push w940 emptyBook))))))))))
def g942 : Family := [[2,12],[13,14]]
theorem w942 : Wins g942 := branching (S:=[g14,g137]) (c:=[0,0,12,0,0,0,0,0,0,0,0,0,2,270,269,0,0]) (by decide +kernel) (push w14 (push w137 emptyBook))
def g943 : Family := [[2,12],[3,15],[13,14,15]]
theorem w943 : Wins g943 := branching (S:=[g887,g137,g942]) (c:=[0,0,12,271,0,0,0,0,0,0,0,0,2,271,271,515,0]) (by decide +kernel) (push w887 (push w137 (push w942 emptyBook)))
def g944 : Family := [[2,12],[3,11,15],[13,15]]
theorem w944 : Wins g944 := branching (S:=[g909,g137,g922]) (c:=[0,0,12,271,0,0,0,0,0,0,0,271,2,271,0,525,0]) (by decide +kernel) (push w909 (push w137 (push w922 emptyBook)))
def g945 : Family := [[6,8],[13,14]]
theorem w945 : Wins g945 := branching (S:=[g14,g523]) (c:=[0,0,0,0,0,0,8,0,6,0,0,0,0,270,269,0,0]) (by decide +kernel) (push w14 (push w523 emptyBook))
def g946 : Family := [[5,6,8],[2,12],[13,14]]
theorem w946 : Wins g946 := branching (S:=[g633,g945,g817,g938,g690]) (c:=[0,0,12,0,0,258,514,0,770,0,0,0,2,1038,1037,0,0]) (by decide +kernel) (push w633 (push w945 (push w817 (push w938 (push w690 emptyBook)))))
def g947 : Family := [[5,6,8],[2,12],[3,11,15],[6,11],[13,14,15]]
theorem w947 : Wins g947 := branching (S:=[g910,g634,g878,g818,g943,g923,g944,g946]) (c:=[0,0,12,267,0,518,779,0,518,0,0,1030,2,1286,1542,1803,0]) (by decide +kernel) (push w910 (push w634 (push w878 (push w818 (push w943 (push w923 (push w944 (push w946 emptyBook))))))))
def g948 : Family := [[2,3,4],[5,6,8],[2,12],[4,10,13],[3,11,15],[6,11,16],[4,8,12,16],[13,14,15,16]]
theorem w948 : Wins g948 := branching (S:=[g844,g620,g865,g767,g802,g879,g885,g904,g911,g924,g931,g941,g947]) (c:=[0,0,12,258,514,770,1040,0,1284,0,1540,1794,2050,2308,2562,2818,3076]) (by decide +kernel) (push w844 (push w620 (push w865 (push w767 (push w802 (push w879 (push w885 (push w904 (push w911 (push w924 (push w931 (push w941 (push w947 emptyBook)))))))))))))
def g949 : Family := [[3,4],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w949 : Wins g949 := branching (S:=[g555,g621,g726,g456]) (c:=[0,0,0,4,259,0,528,0,0,0,0,528,4,528,528,528,772]) (by decide +kernel) (push w555 (push w621 (push w726 (push w456 emptyBook))))
def g950 : Family := [[2,3],[6,11],[13,14,15]]
theorem w950 : Wins g950 := branching (S:=[g456,g779,g489,g496,g497]) (c:=[0,0,3,2,0,0,267,0,0,0,0,262,0,514,770,1026,0]) (by decide +kernel) (push w456 (push w779 (push w489 (push w496 (push w497 emptyBook)))))
def g951 : Family := [[2,3],[6,11,16],[12,16],[13,14,15,16]]
theorem w951 : Wins g951 := branching (S:=[g621,g728,g950]) (c:=[0,0,3,2,0,0,272,0,0,0,0,272,272,272,272,272,524]) (by decide +kernel) (push w621 (push w728 (push w950 emptyBook)))
def g952 : Family := [[2,3,4],[6,16],[4,12,16],[13,14,15,16]]
theorem w952 : Wins g952 := branching (S:=[g726,g580,g728,g730,g803]) (c:=[0,0,16,272,528,0,784,0,0,0,0,0,784,784,784,784,1030]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w803 emptyBook)))))
def g953 : Family := [[2,3,4],[6,11,16],[4,16],[13,14,15,16]]
theorem w953 : Wins g953 := branching (S:=[g555,g728,g730,g456]) (c:=[0,0,4,4,272,0,528,0,0,0,0,528,0,528,528,528,772]) (by decide +kernel) (push w555 (push w728 (push w730 (push w456 emptyBook))))
def g954 : Family := [[2,3,4],[6,11,16],[4,12,16],[14,15,16]]
theorem w954 : Wins g954 := branching (S:=[g726,g580,g728,g730,g489]) (c:=[0,0,16,272,528,0,784,0,0,0,0,784,784,0,784,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w489 emptyBook)))))
def g955 : Family := [[2,3,4],[6,11,16],[4,12,16],[13,15,16]]
theorem w955 : Wins g955 := branching (S:=[g726,g580,g728,g730,g496]) (c:=[0,0,16,272,528,0,784,0,0,0,0,784,784,784,0,784,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w496 emptyBook)))))
def g956 : Family := [[2,3,4],[6,11,16],[4,12,16],[13,14,16]]
theorem w956 : Wins g956 := branching (S:=[g726,g580,g728,g730,g497]) (c:=[0,0,16,272,528,0,784,0,0,0,0,784,784,784,784,0,1028]) (by decide +kernel) (push w726 (push w580 (push w728 (push w730 (push w497 emptyBook)))))
def g957 : Family := [[2,7,12],[3,7,11,15],[13,14,15]]
theorem w957 : Wins g957 := branching (S:=[g0,g137,g191,g14]) (c:=[0,0,7,7,0,0,0,271,0,0,0,7,7,527,527,775,0]) (by decide +kernel) (push w0 (push w137 (push w191 (push w14 emptyBook))))
def g958 : Family := [[2,7,12],[3,7,15],[13,14,15]]
theorem w958 : Wins g958 := branching (S:=[g0,g137,g191,g14]) (c:=[0,0,7,7,0,0,0,271,0,0,0,0,7,527,527,775,0]) (by decide +kernel) (push w0 (push w137 (push w191 (push w14 emptyBook))))
def g959 : Family := [[2,7,12],[3,7,11]]
theorem w959 : Wins g959 := branching (S:=[[],g738]) (c:=[0,0,7,7,0,0,0,258,0,0,0,7,7,0,0,0,0]) (by decide +kernel) (push noGoals (push w738 emptyBook))
def g960 : Family := [[2,7,12],[3,7,11,15],[14,15]]
theorem w960 : Wins g960 := branching (S:=[g10,g191,g137,g959]) (c:=[0,0,7,271,0,0,0,527,0,0,0,271,7,0,271,782,0]) (by decide +kernel) (push w10 (push w191 (push w137 (push w959 emptyBook))))
def g961 : Family := [[2,7,12],[3,7,11,15],[13,15]]
theorem w961 : Wins g961 := branching (S:=[g12,g191,g137,g959]) (c:=[0,0,7,271,0,0,0,527,0,0,0,271,7,271,0,781,0]) (by decide +kernel) (push w12 (push w191 (push w137 (push w959 emptyBook))))
def g962 : Family := [[5,6,7],[2,7,12],[3,7,11,15],[6,11],[13,14,15]]
theorem w962 : Wins g962 := branching (S:=[g456,g957,g819,g878,g958,g960,g961,g497]) (c:=[0,0,7,7,0,262,523,774,0,0,0,1030,7,1286,1542,1799,0]) (by decide +kernel) (push w456 (push w957 (push w819 (push w878 (push w958 (push w960 (push w961 (push w497 emptyBook))))))))
def g963 : Family := [[2,3,4],[5,6,7],[2,7,12],[4,7,10,13],[3,7,11,15],[6,11,16],[4,12,16],[13,14,15,16]]
theorem w963 : Wins g963 := branching (S:=[g949,g622,g951,g768,g804,g879,g952,g953,g954,g955,g956,g962]) (c:=[0,0,7,263,519,775,1031,1284,0,0,775,1543,1799,2055,2311,2567,2820]) (by decide +kernel) (push w949 (push w622 (push w951 (push w768 (push w804 (push w879 (push w952 (push w953 (push w954 (push w955 (push w956 (push w962 emptyBook))))))))))))
def g964 : Family := [[7,11,15],[13,14,15,16]]
theorem w964 : Wins g964 := branching (S:=[[],g7]) (c:=[0,0,0,0,0,0,0,15,0,0,0,15,0,15,15,263,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g965 : Family := [[7,12],[10,11,12],[7,11,15],[13,14,15,16]]
theorem w965 : Wins g965 := branching (S:=[g106,g964,g141,g142,g144,g145,g146,g147]) (c:=[0,0,0,0,0,0,0,12,0,0,268,519,775,1031,1287,1543,1799]) (by decide +kernel) (push w106 (push w964 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook))))))))
def g966 : Family := [[11,15],[8,12,16],[13,14,15,16]]
theorem w966 : Wins g966 := branching (S:=[g564,g585,g641,g15,g457]) (c:=[0,0,0,0,0,0,0,0,15,0,0,271,527,271,271,779,1039]) (by decide +kernel) (push w564 (push w585 (push w641 (push w15 (push w457 emptyBook)))))
def g967 : Family := [[7,10,13],[7,11,15],[13,14,15,16]]
theorem w967 : Wins g967 := branching (S:=[g91,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,13,0,0,263,263,0,519,775,1031,1287]) (by decide +kernel) (push w91 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g968 : Family := [[11,12],[8,12,16],[13,14,15,16]]
theorem w968 : Wins g968 := branching (S:=[g3,g9,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,12,0,0,12,267,524,780,1036,1292]) (by decide +kernel) (push w3 (push w9 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g969 : Family := [[10,12],[8,12,16],[13,14,15,16]]
theorem w969 : Wins g969 := branching (S:=[g3,g9,g5,g6,g7,g0]) (c:=[0,0,0,0,0,0,0,0,12,0,12,0,266,524,780,1036,1292]) (by decide +kernel) (push w3 (push w9 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g970 : Family := [[7,11,15]]
theorem w970 : Wins g970 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,11,0,0,0,7,0,0,0,7,0]) (by decide +kernel) (push noGoals emptyBook)
def g971 : Family := [[7,11]]
theorem w971 : Wins g971 := branching (S:=[[]]) (c:=[0,0,0,0,0,0,0,11,0,0,0,7,0,0,0,0,0]) (by decide +kernel) (push noGoals emptyBook)
def g972 : Family := [[7,11,15],[13,14,15]]
theorem w972 : Wins g972 := branching (S:=[[],g14]) (c:=[0,0,0,0,0,0,0,15,0,0,0,15,0,15,15,263,0]) (by decide +kernel) (push noGoals (push w14 emptyBook))
def g973 : Family := [[7,11,15],[8,16],[13,14,15,16]]
theorem w973 : Wins g973 := branching (S:=[g641,g970,g971,g972]) (c:=[0,0,0,0,0,0,0,15,272,0,0,15,0,272,272,528,776]) (by decide +kernel) (push w641 (push w970 (push w971 (push w972 emptyBook))))
def g974 : Family := [[10,11,12],[8,12,16],[14,15,16]]
theorem w974 : Wins g974 := branching (S:=[g5,g452,g143,g10]) (c:=[0,0,0,0,0,0,0,0,12,0,12,12,272,0,528,528,780]) (by decide +kernel) (push w5 (push w452 (push w143 (push w10 emptyBook))))
def g975 : Family := [[10,11,12],[8,12,16],[13,15,16]]
theorem w975 : Wins g975 := branching (S:=[g6,g452,g143,g12]) (c:=[0,0,0,0,0,0,0,0,12,0,12,12,272,528,0,528,780]) (by decide +kernel) (push w6 (push w452 (push w143 (push w12 emptyBook))))
def g976 : Family := [[10,11,12],[8,12,16],[13,14,16]]
theorem w976 : Wins g976 := branching (S:=[g7,g452,g143,g14]) (c:=[0,0,0,0,0,0,0,0,12,0,12,12,272,528,528,0,780]) (by decide +kernel) (push w7 (push w452 (push w143 (push w14 emptyBook))))
def g977 : Family := [[7,10,13],[7,11,15],[13,14,15]]
theorem w977 : Wins g977 := branching (S:=[g91,g0,g10,g970,g14]) (c:=[0,0,0,0,0,0,0,13,0,0,263,263,0,519,781,1031,0]) (by decide +kernel) (push w91 (push w0 (push w10 (push w970 (push w14 emptyBook)))))
def g978 : Family := [[10,11,12],[7,10,13],[7,11,15],[8,12,16],[13,14,15,16]]
theorem w978 : Wins g978 := branching (S:=[g966,g967,g968,g969,g973,g974,g975,g976,g977]) (c:=[0,0,0,0,0,0,0,10,268,0,519,775,1034,1287,1543,1799,2060]) (by decide +kernel) (push w966 (push w967 (push w968 (push w969 (push w973 (push w974 (push w975 (push w976 (push w977 emptyBook)))))))))
def g979 : Family := [[4,13],[4,8,12,16],[13,14,15,16]]
theorem w979 : Wins g979 := branching (S:=[g585,g3,g5,g591,g0]) (c:=[0,0,0,0,13,0,0,0,260,0,0,0,260,516,781,781,1028]) (by decide +kernel) (push w585 (push w3 (push w5 (push w591 (push w0 emptyBook)))))
def g980 : Family := [[10,12],[4,10,13],[4,8,12,16]]
theorem w980 : Wins g980 := branching (S:=[g585,g599,g121,g752,g591,g22]) (c:=[0,0,0,0,10,0,0,0,266,0,524,0,778,1034,0,0,1290]) (by decide +kernel) (push w585 (push w599 (push w121 (push w752 (push w591 (push w22 emptyBook))))))
def g981 : Family := [[4,10,13],[4,8,16],[13,14,15,16]]
theorem w981 : Wins g981 := branching (S:=[g641,g3,g5,g6,g7,g0]) (c:=[0,0,0,0,13,0,0,0,260,0,260,0,0,516,772,1028,1284]) (by decide +kernel) (push w641 (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g982 : Family := [[11,15],[4,8,12,16],[14,15,16]]
theorem w982 : Wins g982 := branching (S:=[g585,g599,g591,g752,g68,g22]) (c:=[0,0,0,0,15,0,0,0,271,0,0,527,783,0,527,1035,1295]) (by decide +kernel) (push w585 (push w599 (push w591 (push w752 (push w68 (push w22 emptyBook))))))
def g983 : Family := [[4,10,13],[4,8,12,16],[13,15,16]]
theorem w983 : Wins g983 := branching (S:=[g585,g6,g591,g35,g22]) (c:=[0,0,0,0,13,0,0,0,260,0,525,0,260,772,0,525,1037]) (by decide +kernel) (push w585 (push w6 (push w591 (push w35 (push w22 emptyBook)))))
def g984 : Family := [[4,10,13],[4,8,12],[13,14,15]]
theorem w984 : Wins g984 := branching (S:=[g457,g0,g10,g22]) (c:=[0,0,0,0,13,0,0,0,260,0,260,0,260,516,781,781,0]) (by decide +kernel) (push w457 (push w0 (push w10 (push w22 emptyBook))))
def g985 : Family := [[10,11,12],[4,10,13],[11,15],[4,8,12,16],[13,14,15,16]]
theorem w985 : Wins g985 := branching (S:=[g966,g595,g979,g980,g981,g982,g983,g592,g984]) (c:=[0,0,0,0,10,0,0,0,267,0,523,783,1035,1290,1547,1803,2059]) (by decide +kernel) (push w966 (push w595 (push w979 (push w980 (push w981 (push w982 (push w983 (push w592 (push w984 emptyBook)))))))))
def g986 : Family := [[2,7,12],[13,14,15,16]]
theorem w986 : Wins g986 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g987 : Family := [[2,7,12],[10,11,12],[7,11,15],[13,14,15,16]]
theorem w987 : Wins g987 := branching (S:=[g95,g190,g986,g141,g142,g144,g145,g146,g147]) (c:=[0,0,7,0,0,0,0,267,0,0,523,775,1031,1287,1543,1799,2055]) (by decide +kernel) (push w95 (push w190 (push w986 (push w141 (push w142 (push w144 (push w145 (push w146 (push w147 emptyBook)))))))))
def g988 : Family := [[7,15],[13,14,15,16]]
theorem w988 : Wins g988 := branching (S:=[[],g7]) (c:=[0,0,0,0,0,0,0,15,0,0,0,0,0,15,15,263,15]) (by decide +kernel) (push noGoals (push w7 emptyBook))
def g989 : Family := [[2,7],[13,14,15,16]]
theorem w989 : Wins g989 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,0,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g990 : Family := [[2,7,12],[14,15,16]]
theorem w990 : Wins g990 := branching (S:=[g5,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,0,271,270,270]) (by decide +kernel) (push w5 (push w191 emptyBook))
def g991 : Family := [[2,7,12],[13,15,16]]
theorem w991 : Wins g991 := branching (S:=[g6,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,271,0,269,269]) (by decide +kernel) (push w6 (push w191 emptyBook))
def g992 : Family := [[2,7,12],[13,14,16]]
theorem w992 : Wins g992 := branching (S:=[g7,g191]) (c:=[0,0,7,0,0,0,0,2,0,0,0,0,2,270,269,0,269]) (by decide +kernel) (push w7 (push w191 emptyBook))
def g993 : Family := [[2,7,12],[11,12],[7,11,15],[13,14,15,16]]
theorem w993 : Wins g993 := branching (S:=[g964,g190,g988,g989,g990,g991,g992,g192]) (c:=[0,0,12,0,0,0,0,267,0,0,0,524,779,1035,1291,1547,1803]) (by decide +kernel) (push w964 (push w190 (push w988 (push w989 (push w990 (push w991 (push w992 (push w192 emptyBook))))))))
def g994 : Family := [[2,4],[13,14,15,16]]
theorem w994 : Wins g994 := branching (S:=[g3,g5,g6,g7,g0]) (c:=[0,0,4,0,2,0,0,0,0,0,0,0,0,258,514,770,1026]) (by decide +kernel) (push w3 (push w5 (push w6 (push w7 (push w0 emptyBook)))))
def g995 : Family := [[2,4],[4,8,16],[13,14,15,16]]
theorem w995 : Wins g995 := branching (S:=[g3,g9,g5,g6,g7,g0]) (c:=[0,0,4,0,258,0,0,0,4,0,0,0,0,516,772,1028,1284]) (by decide +kernel) (push w3 (push w9 (push w5 (push w6 (push w7 (push w0 emptyBook))))))
def g996 : Family := [[10,12],[14,15,16]]
theorem w996 : Wins g996 := branching (S:=[g5,g35,g37,g10]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,0,266,522,778]) (by decide +kernel) (push w5 (push w35 (push w37 (push w10 emptyBook))))
def g997 : Family := [[10,12],[13,15,16]]
theorem w997 : Wins g997 := branching (S:=[g6,g35,g112,g12]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,266,0,522,778]) (by decide +kernel) (push w6 (push w35 (push w112 (push w12 emptyBook))))
def g998 : Family := [[10,12],[13,14,16]]
theorem w998 : Wins g998 := branching (S:=[g7,g37,g112,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,266,522,0,778]) (by decide +kernel) (push w7 (push w37 (push w112 (push w14 emptyBook))))
def g999 : Family := [[10,12],[13,14,15]]
theorem w999 : Wins g999 := branching (S:=[g0,g10,g12,g14]) (c:=[0,0,0,0,0,0,0,0,0,0,12,0,10,266,522,778,0]) (by decide +kernel) (push w0 (push w10 (push w12 (push w14 emptyBook))))
end StripBook.Higher.Jagged.Sharp
