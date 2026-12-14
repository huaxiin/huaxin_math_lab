"""Build the three vector graphics in the accompanying XeLaTeX note.
Run in a separate output directory, with vector_check.py on PYTHONPATH.
Requires reportlab, Python 3.9+ and Microsoft YaHei TTC fonts.
"""
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as h
from vector_check import DIR, START
from math import hypot
import os
for key,font in [('cn','msyh.ttc'),('bd','msyhbd.ttc')]:
    pdfmetrics.registerFont(TTFont(key,str(Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'/font),subfontIndex=0))
NAVY='#1C3046'; TEAL='#006F6D'; GOLD='#AD5720'; BLUE='#325FB2'; RED='#933D64'
GREY='#53667B'; PALE='#F0F5F7'; WHITE='#FFFFFF'
def start(name,w,v):
    global C
    C=Canvas(name+'.pdf',pagesize=(w,v))
    C.setTitle('平面连珠中的向量防守')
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
start('route',458,65)
for i,(t,d,u,c) in enumerate([
        ('固定向量','每格事先赋值','全盘分成两个无关集',TEAL),
        ('动态应手','白在另一组内选格','每轮维持黑子无关',BLUE),
        ('检验覆盖','每条目标线必须相关','一处独立即可暴露缺口',GOLD)]):
    x=161*i
    box(x,0,136,65,PALE)
    label(x+68,44,t,11,c,True,True)
    label(x+68,26,d,9.2,NAVY,False,True)
    label(x+68,10,u,9.2,NAVY,False,True)
    if i<2:
        for dy in (4,-4):line(x+150,32,x+146,32+dy,TEAL,1.4)
        line(x+141,32,x+150,32,TEAL,1.4)
C.save()
start('group',458,98)
box(0,0,458,98,PALE)
label(13,77,'一条直线上的两个区间组',10.3,TEAL,True)
label(253,77,'共用一个格就归在同组',9.1,GREY)
X=lambda i:23+26*i
for i in range(17):
    x=X(i)
    if i<16:line(x,46,x+26,46,'#9AAFBC',0.9)
    f=TEAL if 1<=i<=7 else GOLD if 10<=i<=12 else '#98AEBB'
    dot(x,46,3.3,f)
    label(x,29,str(i),8.4,f,False,True)
for (l,r,y,c) in [(1,4,56,TEAL),(4,7,64,TEAL),(10,12,56,GOLD)]:
    line(X(l),y,X(r),y,c,1.8)
    for x in (X(l),X(r)):line(x,y,x,y-4,c,1.5)
label(126,8,'两段长四，共占七格',9,TEAL,True,True)
label(310,8,'一段长三，占三格',9,GOLD,True,True)
C.save()
start('pairs',458,207)
box(0,0,458,207,PALE)
U=lambda a:31+a*20
V=lambda a:31+a*20
for i in range(8):
    line(U(i),V(0),U(i),V(7),'#D4DEE4',.65)
    line(U(0),V(i),U(7),V(i),'#D4DEE4',.65)
    label(U(i),7,str(i),8,GREY,False,True)
    label(8,V(i)-3,str(i),8,GREY,False,True)
COL=(TEAL,BLUE,GOLD,RED)
def pair(x,y,dx,dy,c):
    X0=U(x);Y0=V(y);v=X0+20*dx;w=Y0+20*dy
    line(X0,Y0,v,w,c,1.7)
    dot(X0,Y0,3.6,c);dot(v,w,3.6,c);dot(v,w,2.0,WHITE)
C.saveState()
clip=C.beginPath();clip.rect(20.8,20.8,160.4,160.4);C.clipPath(clip,stroke=0)
for (dx,dy),roots,c in zip(DIR,START,COL):
    for x,y in roots:
        for a in (-8,0,8):
            for b in (-8,0,8):pair(x+a,y+b,dx,dy,c)
C.restoreState()
C.setDash(2,3)
for z in (21,181):
    line(z,21,z,181,'#8499A8',.7)
    line(21,z,181,z,'#8499A8',.7)
C.setDash()
label(189,179,'y',9,TEAL,True);label(190,8,'x',9,TEAL,True)
label(216,177,'九连的周期配对',12,TEAL,True)
for i,(c,s) in enumerate(zip(COL,['横向','竖向','正斜','负斜'])):
    x=219+94*(i%2); y=154-22*(i//2)
    line(x,y,x+16,y,c,1.8)
    dot(x,y,3.6,c);dot(x+16,y,3.6,c);dot(x+16,y,1.9,WHITE)
    label(x+25,y-3.4,s,9.6,c,True)
for i,s in enumerate(['实心点是起点，空心点是配对的后继。','虚线框在横、竖方向每八格重复一次。','穿出框的短线接到相邻副本中的格子。']):
    label(216,103-i*17,s,9.3,GREY)
label(216,42,'看最上面一行',9.7,TEAL,True)
label(216,23,'横向起点在第 3 列，与第 4 列配成一对。',9.3,NAVY)
C.save()
