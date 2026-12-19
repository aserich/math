"""Static analytic figure. Requires Matplotlib, independently of the solver."""
import csv
from pathlib import Path
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import PercentFormatter

INK="#162638"
SOFT="#526579"
BLUE="#006788"
ORANGE="#B44617"
GREY="#697785"
GRID="#DFE6EB"
BAND="#EDF4F6"


def plot(rows,file):
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,
        "text.color":INK,"axes.labelcolor":SOFT,"xtick.color":SOFT,"ytick.color":SOFT,
        "axes.axisbelow":True,"axes.spines.top":False,"axes.spines.right":False,
        "axes.spines.left":False,"axes.edgecolor":GRID,"svg.hashsalt":"gaussian"})
    fig=plt.figure(figsize=(12.8,7.8))
    grid=fig.add_gridspec(2,3,height_ratios=[2.15,1],left=.095,right=.974,
                          bottom=.182,top=.795,hspace=.16,wspace=.105)
    fig.text(.047,.936,"Exact recovery of three shuffled Gaussian lists",fontsize=19,weight="bold")
    fig.text(.048,.895,"2,000 paired trials at each setting. Shading marks the interval from 2 to 3 in cut information.",fontsize=11,color=SOFT)
    handles=[Line2D([],[],color=BLUE,marker="o",lw=2.3,label="Ordinary linear LP"),
             Line2D([],[],color=ORANGE,marker="s",lw=2.3,label="Transformed LP"),
             Line2D([],[],color=GREY,marker="^",ls=(0,(3,3)),lw=1.7,label="Half-edge certificate passes")]
    fig.legend(handles=handles,frameon=False,ncol=3,loc="upper left",
               bbox_to_anchor=(.039,.879),handlelength=2.4,columnspacing=2.1,fontsize=10)
    for j,n in enumerate((8,16,32)):
        data=sorted([r for r in rows if int(r["n"])==n and r["group"]=="main"],
                    key=lambda r:float(r["b"]))
        assert len(data)==5
        def col(key):
            return np.array([float(d[key]) for d in data])
        x=col("cut_ratio")
        up=fig.add_subplot(grid[0,j])
        down=fig.add_subplot(grid[1,j])
        for ax in (up,down):
            ax.axvspan(2,3,color=BAND,lw=0,zorder=-2)
            ax.grid(axis="y",color=GRID,lw=.75)
            ax.set_xlim(1.39,3.39)
            ax.set_xticks([1.5,2,2.5,3])
            ax.tick_params(length=0,pad=5)
            if j:
                ax.tick_params(labelleft=False)
        up.set_title(f"{n} rows  ·  {int(data[0]['d']):,} features",loc="left",
                     fontsize=11,weight="bold",pad=7,color=INK)
        up.set_ylim(-.03,1.055)
        up.set_yticks(np.arange(0,1.01,.2))
        up.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
        up.tick_params(labelbottom=False)
        up.plot(x,col("half_pass")/col("trials"),color=GREY,lw=1.75,ls=(0,(3,3)),
                marker="^",markersize=5,markeredgecolor="white",markeredgewidth=.6)
        for name,clr,m in [("linear",BLUE,"o"),("transform",ORANGE,"s")]:
            y=col(name+"_rate")
            err=[y-col(name+"_lo"), col(name+"_hi")-y]
            up.errorbar(x,y,yerr=err,fmt=m+"-",color=clr,ecolor=clr,
                        lw=2.3,elinewidth=1.2,capsize=3,ms=6,markeredgecolor="white",mew=.6)
        y=100*col("delta")
        err=[y-100*col("delta_lo"),100*col("delta_hi")-y]
        down.axhline(0,color=INK,linewidth=.85)
        down.errorbar(x,y,yerr=err,fmt="o",color=INK,elinewidth=1.5,
                      capsize=3,ms=5,zorder=4)
        down.set_ylim(-25,3)
        down.set_yticks([-20,-10,0])
        if not j:
            up.set_ylabel("Share of trials",labelpad=8)
            down.set_ylabel("F − linear\n(pct. points)",labelpad=11)
    fig.text(.53,.115,r"Minimum cut information   $I_*\, /\, \log n$",fontsize=11,ha="center")
    fig.text(.048,.063,"Each success requires every row matched uniquely. Lower panels show transformed minus ordinary exact recovery.",
             color=SOFT,fontsize=9.5)
    fig.text(.048,.032,"Whiskers show pointwise 95% intervals. The half-edge check uses the true matching for diagnosis only.",
             color=SOFT,fontsize=9.5)
    fig.savefig(file,dpi=170,facecolor="white")
    plt.close(fig)


if __name__=="__main__":
    base=Path(sys.argv[1])
    with (base/"by_cell.csv").open() as f:
        plot(list(csv.DictReader(f)),base/"comparison.png")
