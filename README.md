# Asymptotics for $f$-rulers

Let $D_f(n)$ be the minimum diameter of an $n$-mark integer ruler in which each positive distance $d$ occurs at most $f(d)$ times, where $f$ takes nonnegative integer values. If $f(d)/d^a\to L>0$ for a real $a\ge 1$, then

$$
\lim_{n\to\infty}\frac{D_f(n)}{n^{(a+2)/(a+1)}}
= \frac{(a+1)^{(a+2)/(a+1)}}{(a+2)L^{1/(a+1)}}.
$$

The Lean theorem is `QRuler.main_f_nat`.

## Run the Lean formalisation

With Elan installed, run these commands from the repository root.

```sh
cd formal
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```
