import Game.Topics.Quantifiers

World "Quantifiers"
Level 25
Title "実数列の収束条件を否定する"

Introduction "
実数列 `a` が `L` に収束するとは、どんな正の許容誤差 `ε` に対しても、ある番号 `N` 以降のすべての項が `|a n - L| < ε` を満たすことです。添字は正の自然数で、`↑n ≥ ↑N` は `N` 番目自身も含みます。

この条件を外側から順に否定しましょう。`0 < ε` と `n.val ≥ N.val` はどちらも含意の前提です。第3回で学んだ `TextII.negImp` をどこで使えるでしょうか。
"

/-- 実数列の収束条件を否定する。 -/
Statement (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  Hint "収束条件の否定から一つの許容誤差を得る向きと、その誤差を使って収束を否定する向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず L に収束するという条件が成り立たないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "「すべての ε で」の否定から、内側の条件が失敗する ε を一つ取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.notAll _).mp {h} with ⟨ε, hε⟩`"
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  Hint (strict := true) "含意が偽なら前提は真で結論は偽です。ε の正値性と、開始番号が存在しないことを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.negImp _ _).mp {hε} with ⟨hpos, hN⟩`"
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  Hint "ε とその正値性を先に渡します。残るのは、どこから先を選んでも誤差の大きい項があることです。"
  Hint (hidden := true) "入力例　`refine ⟨{ε}, {hpos}, ?_⟩`"
  refine ⟨ε, hpos, ?_⟩
  Hint "開始番号を自由に一つ指定してください。ε はすでに固定されています。"
  Hint (hidden := true) "入力例　`intro N`"
  intro N
  Hint (strict := true) "使える開始番号が存在しないので、いま指定した開始番号でも条件は失敗します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn := (TextII.notExists _).mp {hN} {N}`"
  have hn := (TextII.notExists _).mp hN N
  Hint (strict := true) "「それ以降の全項が条件を満たす」の否定から、失敗する項の番号を一つ得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.notAll _).mp {hn} with ⟨n, hn'⟩`"
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  Hint (strict := true) "含意の否定を分けると、その番号は開始番号以上で、誤差は ε 未満ではありません。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.negImp _ _).mp {hn'} with ⟨hge, hbad⟩`"
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  Hint "誤差が ε 未満でないことを ε 以上に直し、見つけた番号と両方の条件を渡しましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{n}, {hge}, (not_lt).mp {hbad}⟩`"
  exact ⟨n, hge, (not_lt).mp hbad⟩
  Hint "逆向きでは、どの開始番号でも条件が破れる許容誤差があるとし、同時に `L` に収束すると仮定します。"
  Hint (hidden := true) "入力例　`intro h hconv`"
  intro h hconv
  Hint "どの開始番号でも条件が破れる正の ε を一つ固定します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨ε, hpos, hfail⟩`"
  rcases h with ⟨ε, hpos, hfail⟩
  Hint (strict := true) "この同じ ε について、収束の仮定から条件を満たす開始番号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hconv} {ε} {hpos} with ⟨N, hN⟩`"
  rcases hconv ε hpos with ⟨N, hN⟩
  Hint (strict := true) "その開始番号を反例の性質に渡し、開始番号以上で誤差が ε 以上となる項を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hfail} {N} with ⟨n, hge, hbad⟩`"
  rcases hfail N with ⟨n, hge, hbad⟩
  Hint "同じ項で誤差が ε 未満かつ ε 以上になりました。二つの不等式は両立しません。"
  Hint (hidden := true) "入力例　`exact (not_lt.mpr {hbad}) ({hN} {n} {hge})`"
  exact (not_lt.mpr hbad) (hN n hge)

NewTheorem TextII.negImp

Conclusion "
### 紙の証明
収束条件を否定すると、ある正の `ε` について、条件を満たす開始番号 `N` が一つもありません。したがって、どの `N` に対しても `n ≥ N` で誤差が `ε` 以上になる項があります。

逆に、このような `ε` があるのに `L` に収束すると仮定します。同じ `ε` に対して収束が保証する `N` を取り、その `N` に対する反例の番号 `n` を選びます。同じ項の誤差が `ε` 未満かつ `ε` 以上になり、矛盾します。

### 紙で考える課題
「数列 `a` が `L` に収束しない」を、`ε`、`N`、`n` を使い、量化記号を使わずに日本語で書いてください。`N` を変えても固定するものは何ですか。`n = N` の項や、誤差がちょうど `ε` の項も反例に使えますか。
"
