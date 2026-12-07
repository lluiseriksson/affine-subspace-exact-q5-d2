#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for Cycle 53 (ARR-2026-NMCA157PRD7H3NG0).
Outputs: figures/fig_exact_q5_d2.pdf and figures/fig_exact_q5_d2.png (300 DPI).
"""
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
})

OUT = pathlib.Path("figures")
OUT.mkdir(exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.35), dpi=300)
fig.subplots_adjust(left=0.055, right=0.985, top=0.86, bottom=0.17, wspace=0.28)

# ----------------------------------------------------------------------------
# Panel (a): F_5^n Stability Surge (eta_0 = 0.28 -> 0.30 -> 0.328) & Eliminations
# ----------------------------------------------------------------------------
ax = axes[0]
eta0 = 0.328
rp = 0.7121
rm = 0.2879
sig = ((1.0 - eta0) ** 2 - rm) / (1.0 - rm)
c5_lb = 0.7603

mu_vals = np.linspace(1.65, 4.35, 300)
var_vals = np.maximum(1e-9, mu_vals - sig * mu_vals ** 2)
cant_vals = var_vals / (var_vals + (mu_vals - 1.0) ** 2)
nt_vals = np.minimum(1.0, rm * mu_vals)
comb_cd = np.maximum(cant_vals, c5_lb * cant_vals + (1.0 - c5_lb) * nt_vals)

M_vals = np.linspace(3.80, 4.36, 200)
# Solve S4 * (1 + (M - S4)/4) = sig * M^2 -> S4^2 - (4+M)*S4 + 4*sig*M^2 = 0
S4_vals = ((4.0 + M_vals) - np.sqrt(np.maximum(0.0, (4.0 + M_vals) ** 2 - 16.0 * sig * M_vals ** 2))) / 2.0
cd1_trans = M_vals / 5.0 - (8.0 / 625.0) * S4_vals * (S4_vals - 1.0)
cd1_nt = rm * M_vals / 5.0

ax.axhline(c5_lb, color="#b22222", linestyle="--", linewidth=1.35, label=r"$c_5^{\mathrm{lb}} = 0.7603$")
ax.plot(mu_vals, comb_cd, color="#1f4e79", linewidth=1.9, label=r"$c=d$: Cantelli + $H(v)$")
ax.plot(M_vals, cd1_trans, color="#d95f02", linewidth=1.9, label=r"$c=d+1$: $K=4$ pair-hit")
ax.plot(M_vals, cd1_nt, color="#2e8b57", linestyle=":", linewidth=1.5, label=r"$c=d+1$: non-trans $H(v)$")
ax.fill_between(mu_vals, comb_cd, c5_lb, where=(comb_cd < c5_lb), color="#1f4e79", alpha=0.07)

ax.set_xlim(1.60, 4.45)
ax.set_ylim(0.10, 0.86)
ax.set_xlabel(r"Coset mass ratio $\mu = |A|/|W|$ or $M = |A|/|W|$")
ax.set_ylabel(r"Upper bound on $\Pr[|F \cap A| = 1]$")
ax.set_title(r"(a) $\mathbb{F}_5^n$ stability at $\eta_0 = 328/1000$ ($d \geq 2$)")
ax.grid(True, linestyle=":", alpha=0.45)
ax.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#cccccc")

# ----------------------------------------------------------------------------
# Panel (b): Cycle 52 -> Cycle 53 Frontier Surge (q=5, d=2 HITS 100% EXACT!)
# ----------------------------------------------------------------------------
ax = axes[1]
labels = [r"$q=5$" + "\n" + r"$d=2$", r"$q=5$" + "\n" + r"$d \geq 3$",
          r"$q=4$" + "\n" + r"$d=2$", r"$q=4$" + "\n" + r"$d \geq 3$"]
c52_vals = [4 / 7, 13 / 24, 1 / 7, 3 / 13]
c53_vals = [4 / 5, 2 / 3, 1 / 6, 19 / 80]
exact_caps = [4 / 5, 596 / 625, 3 / 4, 237 / 256]

x = np.arange(len(labels))
w = 0.34
b1 = ax.bar(x - w / 2, c52_vals, width=w, color="#8fa8bf", edgecolor="#2b3a4a", linewidth=0.7, label="Cycle 52 (prior)")
ax.bar(x[0] + w / 2, c53_vals[0], width=w, color="#1b7837", edgecolor="#1a1a1a", linewidth=0.8, label="Cycle 53 (EXACT)")
ax.bar(x[1:] + w / 2, c53_vals[1:], width=w, color="#1f4e79", edgecolor="#1a1a1a", linewidth=0.8, label="Cycle 53 (new bound)")

# Exact gap markers: c_q(d_0, 0) for d_0 in {2, 3}
for idx, cap in enumerate(exact_caps):
    ax.plot([idx - 0.38, idx + 0.38], [cap, cap], color="#444444", linestyle="--", linewidth=1.0,
            label=r"$c_q(d_0, 0)$ exact gap" if idx == 0 else None)

ax.axhline(2 / 3, color="#1f4e79", linestyle=":", linewidth=1.1, alpha=0.75)
ax.text(3.38, 2 / 3 + 0.015, r"$2/3$", fontsize=8.2, color="#1f4e79", ha="right")

top_tags = [r"$\mathbf{4/5}$" + "\nEXACT!", r"$2/3$", r"$1/6$", r"$19/80$"]
for idx, (val, tag) in enumerate(zip(c53_vals, top_tags)):
    dy = 0.018 if idx > 0 else 0.015
    col = "#1b7837" if idx == 0 else "#1a1a1a"
    ax.text(idx + w / 2, val + dy, tag, ha="center", va="bottom", fontsize=7.9, color=col)

ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylim(0.0, 1.24)
ax.set_ylabel(r"Normalized gap $q^2 \left(\frac{q-1}{q} - \lambda^*_q(d,1)\right)$")
ax.set_title(r"(b) Exact $(5,2)$ settlement & $\{4,5\}$ surges")
ax.grid(True, axis="y", linestyle=":", alpha=0.45)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.9, columnspacing=0.9, handlelength=1.6)

# ----------------------------------------------------------------------------
# Panel (c): Zero-Exception Universal Progression (ALL q >= 3, d >= 2)
# ----------------------------------------------------------------------------
ax = axes[2]
cycles = ["C48", "C49", "C50", "C52", "C53"]
univ = [1 / 19, 1 / 12, 1 / 9, 1 / 7, 1 / 6]
fracs = [r"$1/19$", r"$1/12$", r"$1/9$", r"$1/7$", r"$\mathbf{1/6}$"]

cx = np.arange(len(cycles))
ax.plot(cx, univ, "-o", color="#d95f02", linewidth=2.1, markersize=6.8, markerfacecolor="#ffffff", markeredgewidth=1.8,
        label=r"Universal ($\forall q \geq 3, d \geq 2$)")
ax.fill_between(cx, 0, univ, color="#d95f02", alpha=0.10)

for i, (u, ft) in enumerate(zip(univ, fracs)):
    ax.text(i, u + 0.008, ft, ha="center", va="bottom", fontsize=8.4,
            color="#b34700" if i == len(univ) - 1 else "#333333")

inset_text = (
    r"$d=2$ Exactness Census $[3,151]$:" + "\n"
    r"$\bullet$ Settled: $\mathbf{46/48}$ ($\forall q \geq 5$)" + "\n"
    r"$\bullet$ Open at $d=2$: $\{3, 4\}$ only" + "\n"
    r"$\bullet$ $\forall q \geq 5, d \geq 2$: $2/(3q^2)$"
)
ax.text(
    0.04, 0.95, inset_text, transform=ax.transAxes,
    va="top", ha="left", fontsize=7.8,
    bbox=dict(boxstyle="round,pad=0.38", facecolor="#f7f9fc", edgecolor="#8aa0b8", linewidth=0.8),
)

ax.set_xticks(cx)
ax.set_xticklabels(cycles)
ax.set_xlim(-0.35, 4.45)
ax.set_ylim(0.0, 0.215)
ax.set_xlabel("Verified AIRR release cycle")
ax.set_ylabel(r"Universal constant $c$ in $\frac{q-1}{q} - \frac{c}{q^2}$")
ax.set_title(r"(c) Zero-exception universal bound ($\forall q \geq 3$)")
ax.grid(True, linestyle=":", alpha=0.45)

fig.suptitle(
    r"Cycle 53: Exact Determination $\lambda^*_5(2,1) = 96/125$, Universal $1/(6q^2)$ Bound, and $2/(3q^2)$ for All $q \geq 5$",
    fontsize=11.0, fontweight="bold", y=0.97,
)

fig.savefig(OUT / "fig_exact_q5_d2.pdf")
fig.savefig(OUT / "fig_exact_q5_d2.png", dpi=300)
print("Generated figures/fig_exact_q5_d2.pdf and figures/fig_exact_q5_d2.png")
