#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI figures for the Barnard-Steinerberger
L1-L2 autocorrelation inequality exact resolution manuscript.
"""
import os
import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 9,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# Solve exact parameters via mpmath
mp.mp.dps = 40
s2 = mp.sqrt(2)
pi = mp.pi

def omega_fn(t):
    return pi - 4 * mp.atan(s2 * t) + 2 * s2 * mp.atan(t)

def P_fn(t):
    return 1 - s2 * t + t * mp.atan(t)

def Q_fn(t):
    return 1 - t / s2 + t * mp.atan(t)

def G_fn(t):
    return omega_fn(t) * (1 + 2 * t * t) - 4 * P_fn(t) * Q_fn(t)

t_star = float(mp.findroot(G_fn, mp.mpf("0.17854")))
phi_star = float(mp.atan(t_star))
om_star = float(omega_fn(t_star))
lam_star = 1.0 / om_star
d_star = phi_star / (np.sqrt(2.0) * om_star)
a_star = 0.5 + d_star
s1 = np.sqrt(1.0 + t_star * t_star)
A_star = np.sqrt((1.0 + 2.0 * t_star * t_star) / (2.0 * (1.0 + t_star * t_star)))
c_star = t_star / (np.sqrt(2.0) * s1)
I1_star = float(2 * Q_fn(t_star) / (om_star * s1))
I2_star = float((1 + 2 * t_star * t_star) / (2 * (1 + t_star * t_star)))
mu_star = float(P_fn(t_star) / (om_star * s1))
C3_star = float(mp.sqrt(2 * (1 + 2 * t_star * t_star)) / (2 * Q_fn(t_star)))

def fstar(x):
    ax = np.abs(x)
    out = np.zeros_like(ax, dtype=float)
    m1 = ax <= d_star
    m2 = (ax > d_star) & (ax <= 0.5 - d_star)
    m3 = (ax > 0.5 - d_star) & (ax <= 0.5)
    m4 = (ax > 0.5) & (ax < a_star)
    out[m1] = np.cos(np.sqrt(2.0) * om_star * ax[m1])
    out[m2] = A_star * (np.cos(om_star * (ax[m2] - 0.25)) - np.sin(om_star * (ax[m2] - 0.25)))
    out[m3] = c_star + np.sin(np.sqrt(2.0) * om_star * (0.5 - ax[m3])) / np.sqrt(2.0)
    out[m4] = c_star - np.sin(np.sqrt(2.0) * om_star * (ax[m4] - 0.5)) / np.sqrt(2.0)
    return out

# ============================================================
# Figure 1: Exact Piecewise-Trigonometric Extremizer & K f*
# ============================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

xs = np.linspace(-0.75, 0.75, 1501)
fs = fstar(xs)
# Compute Kf*(x) accurately on grid via trapezoid
ys = np.linspace(-a_star, a_star, 4001)
fys = fstar(ys)
dy = ys[1] - ys[0]
cdf = np.concatenate([[0.0], np.cumsum(0.5 * (fys[:-1] + fys[1:]) * dy)])
def eval_cdf(z):
    return np.interp(z, ys, cdf, left=0.0, right=cdf[-1])
Kfs = eval_cdf(xs + 0.5) - eval_cdf(xs - 0.5)

# Panel (a): f*(x) with shaded 3-region decomposition on [0, a*]
ax1.axvspan(0, d_star, color="#dbeafe", alpha=0.85, label=r"Core $[0,\delta^*]$ ($\sqrt{2}\omega^*$)")
ax1.axvspan(d_star, 0.5 - d_star, color="#fef3c7", alpha=0.75, label=r"Mid $[\delta^*,\frac{1}{2}-\delta^*]$ ($\omega^*$)")
ax1.axvspan(0.5 - d_star, a_star, color="#dcfce7", alpha=0.85, label=r"Coupled $[\frac{1}{2}-\delta^*,a^*]$ ($\sqrt{2}\omega^*$)")
ax1.plot(xs, fs, color="#1e3a8a", lw=2.2, label=r"Exact $f^*(x)$ ($f^*(0)=1$)")
# Overlay parabola bootstrap (rescaled to same f(0)=1)
g_par = np.maximum(0.0, 1.0 - 4.0 * xs * xs)
ax1.plot(xs, g_par, color="#dc2626", lw=1.3, ls="--", alpha=0.8, label=r"Parabola $(1-4x^2)_+$ ($0.8045$)")
ax1.axvline(0.5, color="#475569", lw=0.9, ls=":")
ax1.axvline(a_star, color="#15803d", lw=1.0, ls="-.")
ax1.annotate(r"$a^* \approx 0.5471$", xy=(a_star, 0.02), xytext=(0.565, 0.22),
             arrowprops=dict(arrowstyle="->", color="#15803d", lw=0.9), fontsize=8.8, color="#15803d")
ax1.set_xlim(-0.72, 0.72)
ax1.set_ylim(-0.04, 1.08)
ax1.set_xlabel(r"$x$")
ax1.set_ylabel(r"Amplitude $f(x)$")
ax1.set_title(r"(a) Exact Piecewise-Trigonometric Extremizer $f^*$")
ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

# Panel (b): Euler-Lagrange identity Kf*(x) vs lam* f*(x) + mu*
ax2.plot(xs, Kfs, color="#0f766e", lw=2.3, label=r"$(K f^*)(x) = \int_{x-1/2}^{x+1/2} f^*(y)\,dy$")
ax2.plot(xs, lam_star * fs + mu_star, color="#ea580c", lw=1.6, ls="--", label=r"$\lambda^* f^*(x) + \mu^*$")
ax2.axhline(mu_star, color="#64748b", lw=1.0, ls=":", label=r"Threshold $\mu^* \approx 0.2892$")
ax2.axvline(a_star, color="#15803d", lw=0.9, ls="-.")
ax2.axvline(-a_star, color="#15803d", lw=0.9, ls="-.")
ax2.set_xlim(-0.75, 0.75)
ax2.set_ylim(0.0, 0.72)
ax2.set_xlabel(r"$x$")
ax2.set_ylabel(r"Value")
ax2.set_title(r"(b) Euler–Lagrange Identity & Exterior Dominance")
ax2.legend(loc="lower center", frameon=True, framealpha=0.92, fontsize=8.2)

fig.tight_layout()
fig.savefig(os.path.join(FIG_DIR, "fig1_extremizer_euler_lagrange.png"), dpi=300, bbox_inches="tight")
plt.close(fig)

# ============================================================
# Figure 2: Global Monotonicity G(t), Regime Curve C3(a), History
# ============================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

ts = np.linspace(0.0, 1.0 / np.sqrt(2.0) - 1e-6, 400)
Gs = np.array([float(G_fn(t)) for t in ts])
C3_t = np.array([float(mp.sqrt(2 * (1 + 2 * t * t)) / (2 * Q_fn(t))) for t in ts])
# Also compute exact C3(t) along the 3-region branch (off stationarity)
C3_branch = []
a_branch = []
for t in ts:
    phi = np.arctan(t)
    om = float(omega_fn(t))
    d = phi / (np.sqrt(2.0) * om)
    s1_t = np.sqrt(1.0 + t * t)
    i1 = 2.0 * float(Q_fn(t)) / (om * s1_t)
    i2 = (1.0 + 2.0 * t * t) / (2.0 * (1.0 + t * t))
    mu = float(P_fn(t)) / (om * s1_t)
    q = i2 / om + mu * i1
    C3_branch.append(q / (i1 * np.sqrt(i2)))
    a_branch.append(0.5 + d)

ax1.axhline(0.0, color="#94a3b8", lw=0.9, ls="--")
ax1.plot(ts, Gs, color="#1d4ed8", lw=2.2, label=r"Balance function $G(t)$")
ax1.scatter([t_star], [0.0], color="#dc2626", s=50, zorder=5, label=rf"Unique root $t^* \approx {t_star:.5f}$")
ax1.annotate(r"$\min G'(t) \approx 3.322 > 3$" + "\n" + r"(certified $\geq 3.2288$)",
             xy=(0.45, float(G_fn(0.45))), xytext=(0.20, 1.35),
             arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=1.0),
             fontsize=9, bbox=dict(boxstyle="round,pad=0.3", fc="#eff6ff", ec="#93c5fd"))
ax1.set_xlim(0.0, 0.72)
ax1.set_ylim(-1.05, 2.05)
ax1.set_xlabel(r"Parameter $t = \tan\phi \in [0, 1/\sqrt{2}]$")
ax1.set_ylabel(r"$G(t)$")
ax1.set_title(r"(a) Strictly Monotone Transcendental Balance $G(t)$")
ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.5)

# Panel (b): Complete support-radius phase diagram + historical constants
a_r1 = np.linspace(0.05, 0.25, 60)
c_r1 = np.sqrt(2.0 * a_r1)
a_r2 = np.linspace(0.251, 0.50, 120)
c_r2 = []
for a in a_r2:
    gam = 0.5 - a
    lam = (4.0 * a - 1.0) / np.pi
    i1 = 2.0 * (gam + lam)
    mu = 2.0 * gam + lam
    q = 0.5 * lam + mu * i1
    c_r2.append(q / (i1 * np.sqrt(0.5)))

ax2.axvspan(0.0, 0.25, color="#fee2e2", alpha=0.45, label=r"Regime I ($a \leq \frac{1}{4}$)")
ax2.axvspan(0.25, 0.50, color="#fef3c7", alpha=0.45, label=r"Regime II ($\frac{1}{4} < a \leq \frac{1}{2}$)")
ax2.axvspan(0.50, 0.75, color="#dcfce7", alpha=0.40, label=r"Regime III ($\frac{1}{2} < a < \frac{3}{4}$)")
ax2.axvspan(0.75, 0.90, color="#f1f5f9", alpha=0.80, hatch="//", label=r"Regime IV ($a \geq \frac{3}{4}$, SOS excluded)")
ax2.plot(a_r1, c_r1, color="#b91c1c", lw=1.8)
ax2.plot(a_r2, c_r2, color="#d97706", lw=1.8)
ax2.plot(a_branch, C3_branch, color="#15803d", lw=2.3, label=r"3-region ODE branch $\mathcal{J}(f_a)$")
ax2.scatter([a_star], [C3_star], color="#dc2626", s=55, zorder=6)
ax2.axhline(0.91, color="#6b7280", lw=1.0, ls=":", label=r"Barnard–Steinerberger (2020): $0.91$")
ax2.axhline(0.87, color="#7c3aed", lw=1.1, ls="--", label=r"Madrid–Ramos (2021): $0.87$")
ax2.annotate(r"Exact $C_3^* \approx 0.80559$", xy=(a_star, C3_star), xytext=(0.30, 0.835),
             arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.0), fontsize=8.6, color="#991b1b")
ax2.set_xlim(0.15, 0.88)
ax2.set_ylim(0.70, 0.935)
ax2.set_xlabel(r"Support half-width $a$")
ax2.set_ylabel(r"Rayleigh quotient $\mathcal{J}(f)$")
ax2.set_title(r"(b) Complete Support Phase Diagram & Record Improvement")
ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.9, ncol=1)

fig.tight_layout()
fig.savefig(os.path.join(FIG_DIR, "fig2_monotonicity_phase_diagram.png"), dpi=300, bbox_inches="tight")
plt.close(fig)

# ============================================================
# Figure 3: Discrete Corollary Convergence & Historical Gap Closure
# ============================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

Ns = [2, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128]
ratios_fstar = []
ratios_ind = []
for N in Ns:
    h = 1.0 / (2 * N)
    ks = np.arange(-2 * N, 2 * N + 1)
    w = fstar(ks * h)
    corr = np.correlate(w, w, mode="full")
    mid = len(w) - 1
    S = sum((0.5 if abs(j) == N else 1.0) * corr[mid + j] for j in range(-N, N + 1))
    ratios_fstar.append(S / (np.sqrt(2.0 * N) * np.sum(w) * np.sqrt(np.sum(w * w))))
    # Best interval indicator 1_{[1..M]} (M ~ 1.5*N)
    best_i = 0.0
    for M in range(max(1, N), 2 * N + 1):
        S_i = sum(max(0, M - abs(j)) for j in range(-(N - 1), N)) + max(0, M - N)
        val = S_i / (np.sqrt(2.0 * N) * (M ** 1.5))
        if val > best_i:
            best_i = val
    ratios_ind.append(best_i)

ax1.plot(Ns, ratios_fstar, "o-", color="#1e3a8a", lw=1.9, ms=4.5, label=r"Sampled $f^*$ discrete ratio $\mathcal{J}_N/\sqrt{2N}$")
ax1.plot(Ns, ratios_ind, "s--", color="#0f766e", lw=1.5, ms=4.0, label=r"Optimal interval $1_{[1..M]}$ ($\to \frac{4}{3\sqrt{3}}$)")
ax1.axhline(C3_star, color="#dc2626", lw=1.4, ls="-.", label=rf"Exact limit $C_3^* \approx {C3_star:.6f}$")
ax1.axhline(4.0 / (3.0 * np.sqrt(3.0)), color="#64748b", lw=1.0, ls=":", label=r"Interval limit $\frac{4}{3\sqrt{3}} \approx 0.76980$")
ax1.set_xscale("log", base=2)
ax1.set_ylim(0.755, 0.812)
ax1.set_xlabel(r"Discrete bandwidth $N$ (log scale)")
ax1.set_ylabel(r"Normalized ratio $S_N(w) / (\sqrt{2N}\|w\|_1\|w\|_2)$")
ax1.set_title(r"(a) Sharp Asymptotic Convergence of Discrete Corollary")
ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)

# Panel (b): Historical progress bar chart (upper & lower bounds collapsing to exact C3*)
labels = [
    "Trivial\n(Young)",
    "Barnard &\nSteinerberger\n(2020)",
    "Madrid &\nRamos\n(2021)",
    "This Work\n(Exact\nSharp $C_3^*$)",
    "Parabola\nWitness\n$(1-4x^2)_+$",
    "Optimal\nInterval\n$4/(3\\sqrt{3})$",
]
vals = [1.0, 0.91, 0.87, C3_star, np.sqrt(6627.0 / 10240.0), 4.0 / (3.0 * np.sqrt(3.0))]
colors = ["#94a3b8", "#60a5fa", "#818cf8", "#dc2626", "#16a34a", "#0d9488"]
bars = ax2.bar(range(len(labels)), vals, color=colors, width=0.62, edgecolor="#1e293b", linewidth=0.7)
ax2.axhline(C3_star, color="#dc2626", lw=1.1, ls="--", alpha=0.7)
for bar, v in zip(bars, vals):
    ax2.text(bar.get_x() + bar.get_width() / 2.0, v + 0.006, f"{v:.4f}",
             ha="center", va="bottom", fontsize=8.2, fontweight="bold")
ax2.set_xticks(range(len(labels)))
ax2.set_xticklabels(labels, fontsize=7.6)
ax2.set_ylim(0.72, 1.055)
ax2.set_ylabel(r"Constant bound")
ax2.set_title(r"(b) Collapse of Upper & Lower Bounds to Exact $C_3^*$")

fig.tight_layout()
fig.savefig(os.path.join(FIG_DIR, "fig3_discrete_convergence_history.png"), dpi=300, bbox_inches="tight")
plt.close(fig)
print("Generated all 3 figures cleanly in", FIG_DIR)
