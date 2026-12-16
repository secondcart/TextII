import Game.Topics.Quantifiers

World "Quantifiers"
Level 25
Title "演習4.4(3)：実数列の収束条件を否定する"

Introduction "
総仕上げです。a は正の自然数で添字付けされた実数列、L は極限候補です。収束条件を否定すると、ある正の ε に対し、どの N に対しても N 以降に ε 以上離れた項が存在します。まずは量化の否定と前回の含意の否定を組み合わせます。
"

/-- 演習4.4(3)：実数列の収束条件を否定する。表示された命題を証明してください。 -/
Statement (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で両方向に分けます。"
  constructor
  Hint "順方向です。 で収束条件の否定を仮定します。"
  Hint (hidden := true) "順方向です。`intro h` で収束条件の否定を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases (TextII.notAll _).mp {h} with ⟨ε, hε⟩` で外側の全称量化を否定し ε を得ます。"
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases (TextII.negImp _ _).mp {hε} with ⟨hpos, hN⟩` で含意を否定し、ε の正性と N の存在の否定を得ます。"
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{ε}, {hpos}, ?_⟩` で ε と正性を渡し残りの条件を示します。"
  refine ⟨ε, hpos, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro N` で任意の正の自然数 N を固定します。"
  intro N
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hn := (TextII.notExists _).mp {hN} {N}` で存在の否定を N に適用します。"
  have hn := (TextII.notExists _).mp hN N
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases (TextII.notAll _).mp {hn} with ⟨n, hn'⟩` で全称量化を否定し n を得ます。"
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases (TextII.negImp _ _).mp {hn'} with ⟨hge, hbad⟩` で n≥N と距離の不等式の否定を得ます。"
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{n}, {hge}, (not_lt).mp {hbad}⟩` で n と2条件を渡します。"
  exact ⟨n, hge, (not_lt).mp hbad⟩
  Hint "逆方向です。 で反例条件と収束を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hconv` で反例条件と収束を仮定します。"
  intro h hconv
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨ε, hpos, hfail⟩` で反例の ε を取り出します。"
  rcases h with ⟨ε, hpos, hfail⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hconv} {ε} {hpos} with ⟨N, hN⟩` で収束条件から N を得ます。"
  rcases hconv ε hpos with ⟨N, hN⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hfail} {N} with ⟨n, hge, hbad⟩` で N 以降の範囲外の項を得ます。"
  rcases hfail N with ⟨n, hge, hbad⟩
  Hint "同じ n の距離が ε 未満かつ ε 以上となり矛盾します。。"
  Hint (hidden := true) "同じ n の距離が ε 未満かつ ε 以上となり矛盾します。`exact (not_lt.mpr {hbad}) ({hN} {n} {hge})`。"
  exact (not_lt.mpr hbad) (hN n hge)

NewTheorem TextII.negImp

Conclusion "
否定の条件はすべての項が範囲外であることではありません。どれほど先でも少なくとも一つ範囲外の項があることです。量化の範囲・順序・依存関係を保ち、含意を連言に変えることが重要です。
"
