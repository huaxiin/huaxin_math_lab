"""ReportLab drawings for contacts.tex. Use a separate working directory."""
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as h

from math import hypot
import os
for key,font in [('cn','msyh.ttc'),('bd','msyhbd.ttc')]:
    pdfmetrics.registerFont(TTFont(key,str(Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'/font),subfontIndex=0))
NAVY='#1C3046'; TEAL='#006F6D'; GOLD='#AD5720'; BLUE='#325FB2'; RED='#933D64'
GREY='#53667B'; PALE='#F0F5F7'; WHITE='#FFFFFF'
def start(name,w,v):
    global C
    C=Canvas(name+'.pdf',pagesize=(w,v))
    C.setTitle('七子棋，固定任务与临场选择')
    C.setAuthor('研究笔记')
    C.setLineCap(1)
def label(x,y,s,sz=10,ink=NAVY,b=False,center=False):
    C.setFillColor(h(ink))
    C.setFont('bd' if b else 'cn',sz)
    (C.drawCentredString if center else C.drawString)(x,y,s)
def line(x,y,u,v,c='#CCD9E1',w=1):
    C.setStrokeColor(h(c));C.setLineWidth(w);C.line(x,y,u,v)
def box(x,y,w,v,c):
    C.setFillColor(h(c));C.roundRect(x,y,w,v,3,fill=1,stroke=0)
def dot(x,y,r,c):
    C.setFillColor(h(c));C.circle(x,y,r,fill=1,stroke=0)

DARK='#10364D'; MINT='#DDF2ED'; MILD='#E8F0FA'; SAND='#FAEBDC'; LIGHT='#CEDCE1'
def rect(x,y,w,v,c):
    C.setFillColor(h(c));C.rect(x,y,w,v,stroke=0,fill=1)
def arrow(x,y,to,ink=GREY):
    line(x,y,to,y,ink,1.1)
    line(to-4,y+3,to,y,ink,1.1)
    line(to-4,y-3,to,y,ink,1.1)
def stroke(x,y,r,c,w=1.2):
    C.setLineWidth(w);C.setStrokeColor(h(c));C.circle(x,y,r,fill=0,stroke=1)
def frames(x,y,n,m,r,c=LIGHT):
    for i in range(n+1):line(x+i*r,y,x+i*r,y+r*m,c,.65)
    for j in range(m+1):line(x,y+j*r,x+n*r,y+j*r,c,.65)
def done():C.showPage();C.save()

def board(x,y,n=8,r=21,fill=None,black=(),white=(),circles=(),numbers=True):
    for p in range(n*4):
        a=x+r*(p%4+.5);b=y+r*(p//4+.5)
        c=fill(p) if fill else PALE
        rect(a-.5*r,b-.5*r,r,r,c)
        if p in black:dot(a,b,.413*r,NAVY)
        elif p in white:
            dot(a,b,.411*r,WHITE);stroke(a,b,.4*r,GREY,.9)
        elif p in circles:stroke(a,b,.42*r,GOLD,1.45)
        if numbers:label(a,b-.154*r,p if isinstance(p,str)else str(p),.42*r,
                         WHITE if p in black else NAVY,p in circles or p in black or p in white,True)
    frames(x,y,4,n,r)
    if n==8:line(x-1,y+4*r,x+4*r+1,y+4*r,DARK,1.45)
def stone(x,y,tag,s,ink):dot(x,y,8,ink);label(x,y-3,tag,8.8,WHITE,True,True);label(x+16,y-4,s,11,ink,True)
start('scope',490,158)
label(5,137,'固定的四列带',11,NAVY,True)
u=10
for q in range(3):
    x=5+q*99
    label(x+46,108,('下侧八行','中间八行','上侧八行')[q],9.8,GREY,False,True)
    for j in range(8):
        for t in range(4):
            xx=x+11*j; yy=43+(3-t)*11
            on=t==3 and ((q==0 and j==7)or(q==2 and j==0))
            rect(xx,yy,10,10,TEAL if on else (MILD if q!=1 else MINT))
            if on:dot(xx+5,yy+5,3.4,NAVY)
    if q<2:line(x+93,37,x+93,92,GREY,.8)
label(5,17,'图中由左到右依次是从下到上的各行。深色两点是黑方的起手。',9.1,GREY)
line(311,12,311,146,LIGHT,1.0)
label(327,135,'中间八行的两种任务',11,NAVY,True)
for j in range(7):
    box(328+20*j,96,17,17,TEAL)
    box(328+20*j,42,17,17,GOLD if j in (3,4) else PALE)
label(328,74,'真七连要占满七格',9.8,TEAL,True)
label(328,19,'附加斜二只要求占满两格',9.8,GOLD,True)
done()

start('attack',490,195)
r=21
board(4,11,r=r,black=(4,8,20,24,5,25,6,26,12),white=(1,13,29,17,2,30,7,27),circles=(0,16,28),
      fill=lambda p:MINT if p%4==0 else PALE)
label(106,161,'黑走 12 后，白要在三格中选择',12,NAVY,True)
for i,(k,t,s) in enumerate([('0','黑从 9 开始','最后在 16、22 形成双威胁'),('16','黑从 9 开始','最后在 23、28 形成双威胁'),('28','黑从 0 开始','最后在 11、15 形成双威胁')]):
    y=130-30*i
    stroke(116,y,9,GOLD,1.2);label(116,y-3.2,k,9,GOLD,True,True)
    label(140,y-4,t,10.3,NAVY)
    arrow(225,y,250)
    label(264,y-4,s,10.3,NAVY)
line(106,48,482,48,LIGHT)
label(106,29,'白若走在这三格之外，黑取 16，接下来取 0 或 28 就是竖七。',10.1,TEAL,True)
label(106,10,'黑子用深底表示，白子用白底表示。橙圈是黑走 12 后的三个候选点。',9.3,GREY)
done()

start('links',490,192)
x0=6
for sign,base in ((1,103),(-1,15)):
    for i in range(7):
        x=x0+i*32
        y=base+(i if sign==1 else 6-i)*7
        ink=GREY if i==0 else (BLUE if (i==4 and sign==1)or (i==1 and sign==-1) else TEAL) if i<5 else GOLD
        if i:
            line(x-17,y-7*sign+10,x-1,y+10,LIGHT,1.6)
        box(x,y,27,21,ink)
        l=['7','4','9','14','3','8','13']if sign==1 else ['11','0','13','10','7','20','17']
        label(x+13.5,y+6,l[i],10,WHITE,True,True)
        if i in (0,1,5):
            label(x,y+27,'A' if i==0 else 'B' if i==1 else 'W',9,GREY,True)
line(239,7,239,185,LIGHT)
label(253,168,'上升方向',11.5,TEAL,True)
label(253,145,'斜三取 B 下块的 4、9、14。',10.2,NAVY)
label(253,124,'它受保时，这条线不再要求 W 守 8、13。',10.2,NAVY)
label(253,80,'下降方向',11.5,TEAL,True)
label(253,57,'斜三取 B 上块的 7、10、13。',10.2,NAVY)
label(253,36,'它受保时，这条线不再要求 W 守 17、20。',10.2,NAVY)
done()
start('openings',490,182)
board(4,9,r=20,fill=lambda p:SAND if p in (4,8,20,24) else MINT,circles=(4,8,20,24))
label(104,158,'第一列的四个例外',12,NAVY,True)
label(104,136,'黑在橙圈首着时，先指定哪些竖七要守，结果取决于列的组合。',10.1,GREY)
for x,k in enumerate(('第一列','第二列','第三列','第四列')):
    a=105+x*89
    label(a+32,108,k,10,NAVY,True,True)
    for row in range(2):
        box(a,79-row*24,64,18,TEAL if x in (1,2) or row==0 else SAND)
        label(a+32,84-row*24,'起点 '+str(row),9.1,WHITE if x in (1,2) or row==0 else GOLD,True,True)
label(104,27,'图示一种最优选法。中间两列全选，两边各选一条，共六条。',10.2,TEAL,True)
label(104,8,'也可以把第一列的名额给第四列。反过来分配则不行。',9.8,GREY)
done()

start('count',490,167)
for block,(x,title,r) in enumerate([(2,'事前指定的一个最优方案',(0,1,0,4,0,1,1,4)),(254,'黑 4、白 1 后的一种最优方案',(0,4,2,3,4,4,0,0))]):
    label(x+1,149,title,10.6,NAVY,True)
    for y in range(-3,5):
        label(x+39+(y+3)*23+10,127,str(y).replace('-','−'),9.5,GREY,False,True)
        for col in range(4):
            on=1-r[col]<=y<=r[col+4]
            box(x+39+(y+3)*23,101-col*23,20,19,(BLUE if not block else TEAL) if on else PALE)
    for col in range(4):label(x+3,106-col*23,'列 '+str(col+1),9.2,NAVY)
    line(x+129,31,x+129,121,GREY,.65)
    label(x+38,8,'共 '+str(sum(r))+' 个受保起点',10.2,BLUE if not block else TEAL,True)
line(241,5,241,158,LIGHT)
done()
start('pairs',490,109)
for k in range(6):
    x=5+k*82
    if k%2==0:
        line(x+29,85,x+111,85,TEAL,1.4)
        for d in (29,111):line(x+d,76,x+d,85,TEAL,1.4)
        label(x+70,93,'共用一次换应',9.3,TEAL,True,True)
    for j in range(8):
        c=GOLD if k in (1,2,5)and j==(0,7,0)[k//2] else MINT
        box(x+(j%4)*15,32+(j//4)*17,12,14,c)
    label(x+28,12,'块 '+str(k+1),9.4,NAVY,True,True)
done()
