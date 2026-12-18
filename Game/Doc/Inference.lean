import Game.Topics.Quantifiers
import Mathlib.Tactic.ApplyAt

/-- `cases p` は Bool などの帰納型のコンストラクタに従って場合分けします。 -/
TacticDoc «cases»
/-- True の証明を表すコンストラクタです。 -/
TheoremDoc True.intro as "真の証明（True.intro）"
