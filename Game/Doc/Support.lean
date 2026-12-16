import GameApi

/-! 模範解答から参照する共通の補題と記法。解禁は初めて必要になる経路で指定する。 -/

/-- 共通部分への所属を二つの所属の連言に直します。逆向きにも使えます。 -/
TheoremDoc Set.mem_inter_iff as "Set.mem_inter_iff"

/-- 和集合に入るのは、左右の少なくとも一方に入るときです。 -/
TheoremDoc Set.mem_union as "Set.mem_union"

/-- 差集合に入るのは、左に属し右に属さないときです。 -/
TheoremDoc Set.mem_sdiff as "Set.mem_sdiff"

/-- 開区間への所属を両側の厳密な不等式に直します。 -/
TheoremDoc Set.mem_Ioo as "Set.mem_Ioo"

/-- 補集合への所属は、元の集合に属さないことと同値です。 -/
TheoremDoc Set.mem_compl_iff as "Set.mem_compl_iff"

/-- 条件で作った集合への所属を、その条件そのものに直します。 -/
TheoremDoc Set.mem_ofPred_eq as "Set.mem_ofPred_eq"

/-- 対称性で関係の向きを入れ替えます。等式の証明 h なら `h.symm` が逆向きの証明です。 -/
TheoremDoc «symm» as "symm"

/-- 合成写像を x に作用させると、内側の写像を先に、外側の写像を後に使います。 -/
TheoremDoc Function.comp_apply as "Function.comp_apply"

/-- 端点 a を含む右半直線への所属を `a ≤ x` に直します。 -/
TheoremDoc Set.mem_Ici as "Set.mem_Ici"

/-- 値域への所属を、その値をとる入力が存在するという条件に直します。 -/
TheoremDoc Set.mem_range as "Set.mem_range"

/-- 像への所属は、元の集合の中に原像があることと同値です。 -/
TheoremDoc Set.mem_image as "Set.mem_image"

/-- 閉区間への所属を両端を含む二つの不等式に直します。 -/
TheoremDoc Set.mem_Icc as "Set.mem_Icc"

/-- 逆像への所属は、その元を写した値が指定された集合に入ることと同値です。 -/
TheoremDoc Set.mem_preimage as "Set.mem_preimage"

/-- 任意の元が全体集合に属します。 -/
TheoremDoc Set.mem_univ as "Set.mem_univ"

/-- Fin の二つの元は、自然数としての値が一致すれば等しくなります。 -/
TheoremDoc Fin.ext as "Fin.ext"

/-- 自然数の右から 0 を加えても値は同じです。 -/
TheoremDoc Nat.add_zero as "Nat.add_zero"

/-- 自然数の左から 0 を加えても値は同じです。 -/
TheoremDoc Nat.zero_add as "Nat.zero_add"

/-- 分子が非正、分母が非負なら商は非正です。 -/
TheoremDoc div_nonpos_of_nonpos_of_nonneg as "div_nonpos_of_nonpos_of_nonneg"

/-- 厳密に大きいと分かっていれば、相手以下であることを否定できます。 -/
TheoremDoc not_le_of_gt as "not_le_of_gt"

/-- 関数どうしの等式から、同じ引数での値の等式を取り出します。 -/
TheoremDoc congrFun as "congrFun"

/-- 以上であれば、より小さいという主張を否定できます。 -/
TheoremDoc not_lt_of_ge as "not_lt_of_ge"

/-- 左から 1 を掛けても値は変わりません。 -/
TheoremDoc one_mul as "one_mul"

/-- 先頭と残りで場合分けした関数を 0 で計算します。 -/
TheoremDoc Fin.cases_zero as "Fin.cases_zero"

/-- 先頭と残りで場合分けした関数を後者で計算します。 -/
TheoremDoc Fin.cases_succ as "Fin.cases_succ"

/-- 有限な型の部分集合が有限であることを取り出します。 -/
TheoremDoc Set.toFinite as "Set.toFinite"

/-- 右から加法の単位元 0 を加えても値は変わりません。 -/
TheoremDoc add_zero as "add_zero"

/-- 右から 0 を掛けると積は 0 です。 -/
TheoremDoc MulZeroClass.mul_zero as "MulZeroClass.mul_zero"

/-- 非自明な環では 1 と 0 は異なります。 -/
TheoremDoc one_ne_zero as "one_ne_zero"

/-- 第二引数の後者を、和全体の後者に移します。 -/
TheoremDoc Nat.add_succ as "Nat.add_succ"

/-- 自然数の和の順を交換できます。 -/
TheoremDoc Nat.add_comm as "Nat.add_comm"

/-- 0 の絶対値は 0 です。 -/
TheoremDoc abs_zero as "abs_zero"

/-- 同じ数を引いた差は 0 です。 -/
TheoremDoc sub_self as "sub_self"

/-- 非負の数の絶対値はその数自身です。 -/
TheoremDoc abs_of_nonneg as "abs_of_nonneg"

/-- `show P from h` は、証明 h をどの命題 P の証明として使うかを指定する書き方です。 -/
TacticDoc «show»

/-- 符号を反転しても絶対値は変わりません。 -/
TheoremDoc abs_neg as "abs_neg"

/-- 0 を引いても元の数は変わりません。 -/
TheoremDoc sub_zero as "sub_zero"

/-- 0 から引いた値は加法逆元です。 -/
TheoremDoc zero_sub as "zero_sub"

/-- どの元も自分自身より真に小さくはなりません。 -/
TheoremDoc lt_irrefl as "lt_irrefl"

/-- 同じ中間の値を持つ二つの厳密な不等式をつなぎます。 -/
TheoremDoc lt_trans as "lt_trans"

/-- 等しくないという条件の左右を入れ替えます。 -/
TheoremDoc Ne.symm as "Ne.symm"

/-- 以下であり、かつ等しくないことから厳密な不等式を得ます。 -/
TheoremDoc lt_of_le_of_ne as "lt_of_le_of_ne"

/-- 等式を左から順につないで両端の等式を得ます。 -/
TheoremDoc Eq.trans as "Eq.trans"

/-- 等しい二元は、左辺が右辺以下でもあります。 -/
TheoremDoc le_of_eq as "le_of_eq"

/-- 直積への所属を、第一成分と第二成分それぞれの所属に直します。 -/
TheoremDoc Set.mem_prod as "Set.mem_prod"

/-- 全順序の二つの元について、小さい、等しい、大きいの三つの場合に分けます。 -/
TheoremDoc lt_trichotomy as "lt_trichotomy"
