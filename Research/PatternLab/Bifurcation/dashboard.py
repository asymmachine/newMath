import csv,json,pathlib
data={k:list(csv.DictReader(open(k+'.csv'))) for k in ['crossings','cascade','flip','spreading','scale']}
page="""<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width, initial-scale=1"><title>元胞控制实验</title>
<style>body{background:#f4f4eb;color:#183533;margin:auto;padding:4%;max-width:920px;font:16px/1.7 system-ui}canvas{width:100%;background:#102d32;border-radius:10px}table{width:100%;font:15px/2 monospace;text-align:right}td:first-child,th:first-child{text-align:left}td{border-bottom:1px solid #c8d6ce}select{font:inherit;color:#00685d}h2{margin-top:2em}small{color:#12655d}input{width:100%}</style>
<small>PATTERN LAB　 /　 02　　动力系统</small><h1>一次干预能改变多少元胞？</h1>
<h2>01　密度的倍周期分叉</h2>
<p>每格每轮从全体有放回抽取 12 格，若活格数为 j，以 r j(12−j)/132 的概率激活。图示无限混合极限 x′ = r x(1−x)。有限系统会有抽样噪声。</p>
窗口 <select id="zoom"><option>全景</option><option>第二次放大</option><option>累积点附近</option></select>　<span id="range"></span>
<canvas width=1100 height=410 id="plot"></canvas>
<input type=range min=0 max=1100 value=900 id="cursor"><div id="info"></div>
<p>金线为周期轨道乘子达到 −1 的位置。拖动滑块查看绿色轨道的密度范围。表中两列分别用失稳点和超稳定中心求相邻参数间距比。</p><table id="ratios"></table>
<h2>02　局域二值系统的扩散</h2>
<p>128 格环，激活要求本格或左邻活跃且随机门打开。初态为空。表中为第 256 步的概率估计，每组 2048 次。参考组初始全活。</p>
开门概率 <select id="gate"></select><table id="spread"></table>
<h2>03　连续格点的相位选择</h2>
<p>从非零不动点附近出发，单次扰动每点 +10⁻⁶。末尾连续 32 步，全环相对不动点的偏差交替变号且绝对值超过 0.01。正相在偶数步为正。</p>
r <select id="rate"></select>　初态标准差 <select id="sigma"></select>　步数 <select id="time"></select><table id="phases"></table>
<h2>04　固定干预总量，扩大系统</h2>
<p>r = 3.01，初态标准差 10⁻⁸，第 0 步共加 10⁻⁶，四格各分得四分之一。每列为 96 次试验中第 2048 步达到正相的次数。独立于上组重新抽取初态。</p>
<table id="sizes"></table><script>const D=DATA,$=id=>document.getElementById(id);
function table(id,h,rows){$(id).innerHTML=[h,...rows].map((row,i)=>'<tr>'+row.map(v=>i?'<td>'+v+'</td>':'<th>'+v+'</th>').join('')+'</tr>').join('')}
const fmt=v=>v?Number(v).toFixed(8):'—';
table('ratios',['新周期','失稳点间距比','中心间距比'],D.crossings.map((v,i)=>[2*v.old_period,fmt(v.gap_ratio),fmt(D.cascade[i+1].gap_ratio)]));
let c=$('plot').getContext('2d'),bg,a,b;
table('sizes',['环长','单点','相邻四点','等距四点'],[32,64,128,256,512].map(n=>[n,...['one','clusterQuarter','spreadQuarter'].map(k=>D.scale.find(v=>v.N==n&&v.sites==k).plus)]));
function draw(){[a,b]=[[2.9,3.61],[3.44,3.58],[3.564,3.571]][$('zoom').selectedIndex];$('range').textContent=a+' ≤ r ≤ '+b;
c.clearRect(0,0,1100,410);c.fillStyle='#64e8c7aa';
for(let i=0;i<1100;i++){let r=a+(b-a)*i/1100,x=.5;for(let j=0;j<2300;j++){x=r*x*(1-x);if(j>=2044)c.fillRect(i,410*(.92-x)/.67,1,1)}}
c.fillStyle='#fbb754';for(let v of D.crossings)c.fillRect(1100*(v.flip_r-a)/(b-a),0,1,410);
bg=c.getImageData(0,0,1100,410);inspect()}
function inspect(){let i=+$('cursor').value,r=a+i*(b-a)/1100,x=.5,m=1,M=0;for(let j=0;j<2300;j++){x=r*x*(1-x);if(j>=2044){m=Math.min(m,x);M=Math.max(M,x)}}c.putImageData(bg,0,0);c.fillStyle='white';c.fillRect(i,0,2,410);$('info').textContent='r = '+fmt(r)+'　末 256 步密度范围　'+fmt(m)+' – '+fmt(M)}
$('cursor').oninput=inspect;$('zoom').onchange=draw;draw();
function select(id,data,key,v){let el=$(id);for(let x of new Set(data.map(z=>z[key])))el.add(new Option(x,x));el.value=v;el.onchange=refresh}
select('gate',D.spreading,'p','0.705');select('rate',D.flip,'r','3.0100');select('sigma',D.flip,'sigma','1e-08');select('time',D.flip,'time','2048');
let policies=['单点','相邻两点','对径两点','原位隔 128 步补种','四点等距','第 128 步单点','灭绝后补种一次','全活参考'],plans=['无干预','单点 t=0','单点 t=1','连续四点','等距四点'];
function refresh(){let pct=x=>(100*x/2048).toFixed(2)+'%';table('spread',['干预','存活','≥32 格','平均活格'],D.spreading.filter(v=>v.p==$('gate').value).map((v,i)=>[policies[i],pct(v.survive),pct(v.at_least_32),(+v.mean_live).toFixed(2)]));
table('phases',['干预','正相','反相','未达标'],D.flip.filter(v=>v.r==$('rate').value&&v.sigma==$('sigma').value&&v.time==$('time').value).map((v,i)=>[plans[i],v.phase_plus,v.phase_minus,v.trials-v.phase_plus-v.phase_minus]))}refresh()</script>"""
pathlib.Path('index.html').write_text(page.replace('DATA',json.dumps(data)))
