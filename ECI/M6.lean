import ECI.Gadget

/-!
# `M(6) = 16`

Every ECI family in `A₆` has at most `8` members (`A6_le_8`), hence every ECI family in `S₆` has at
most `16` (`M6_le`, by halving), and `16` is attained (`ECI.S6_eci`, or the Sylow bound).

Proof: translate so that the identity is a member. The other members lie among the `135` even
permutations with an even cycle (`Q6L`; completeness `mem_Q6L` is checked by the kernel over all
`720` permutations). Their adjacency (quotient has an even cycle) is a table of bitmasks checked by
the kernel (`rows6_*`). A verified exhaustive clique search (`noC`, soundness `noC_sound`) run by
the kernel (`search6`, about 36000 nodes) shows that this graph has no clique of size `8`.
-/

open Equiv Function Finset

set_option linter.unusedSectionVars false
set_option Elab.async false

namespace ECI

/-- The 135 even permutations of `Fin 6` with an even cycle, given with their inverses. -/
noncomputable def Q6L : List (Perm (Fin 6)) := [
  ⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩,
  ⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩,
  ⟨![0, 1, 5, 4, 3, 2], ![0, 1, 5, 4, 3, 2], by decide, by decide⟩,
  ⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩,
  ⟨![0, 2, 1, 4, 3, 5], ![0, 2, 1, 4, 3, 5], by decide, by decide⟩,
  ⟨![0, 2, 1, 5, 4, 3], ![0, 2, 1, 5, 4, 3], by decide, by decide⟩,
  ⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩,
  ⟨![0, 3, 4, 1, 2, 5], ![0, 3, 4, 1, 2, 5], by decide, by decide⟩,
  ⟨![0, 3, 5, 1, 4, 2], ![0, 3, 5, 1, 4, 2], by decide, by decide⟩,
  ⟨![0, 4, 2, 5, 1, 3], ![0, 4, 2, 5, 1, 3], by decide, by decide⟩,
  ⟨![0, 4, 3, 2, 1, 5], ![0, 4, 3, 2, 1, 5], by decide, by decide⟩,
  ⟨![0, 4, 5, 3, 1, 2], ![0, 4, 5, 3, 1, 2], by decide, by decide⟩,
  ⟨![0, 5, 2, 4, 3, 1], ![0, 5, 2, 4, 3, 1], by decide, by decide⟩,
  ⟨![0, 5, 3, 2, 4, 1], ![0, 5, 3, 2, 4, 1], by decide, by decide⟩,
  ⟨![0, 5, 4, 3, 2, 1], ![0, 5, 4, 3, 2, 1], by decide, by decide⟩,
  ⟨![1, 0, 2, 3, 5, 4], ![1, 0, 2, 3, 5, 4], by decide, by decide⟩,
  ⟨![1, 0, 2, 4, 3, 5], ![1, 0, 2, 4, 3, 5], by decide, by decide⟩,
  ⟨![1, 0, 2, 5, 4, 3], ![1, 0, 2, 5, 4, 3], by decide, by decide⟩,
  ⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩,
  ⟨![1, 0, 3, 4, 5, 2], ![1, 0, 5, 2, 3, 4], by decide, by decide⟩,
  ⟨![1, 0, 3, 5, 2, 4], ![1, 0, 4, 2, 5, 3], by decide, by decide⟩,
  ⟨![1, 0, 4, 2, 5, 3], ![1, 0, 3, 5, 2, 4], by decide, by decide⟩,
  ⟨![1, 0, 4, 3, 2, 5], ![1, 0, 4, 3, 2, 5], by decide, by decide⟩,
  ⟨![1, 0, 4, 5, 3, 2], ![1, 0, 5, 4, 2, 3], by decide, by decide⟩,
  ⟨![1, 0, 5, 2, 3, 4], ![1, 0, 3, 4, 5, 2], by decide, by decide⟩,
  ⟨![1, 0, 5, 3, 4, 2], ![1, 0, 5, 3, 4, 2], by decide, by decide⟩,
  ⟨![1, 0, 5, 4, 2, 3], ![1, 0, 4, 5, 3, 2], by decide, by decide⟩,
  ⟨![1, 2, 3, 0, 5, 4], ![3, 0, 1, 2, 5, 4], by decide, by decide⟩,
  ⟨![1, 2, 4, 5, 0, 3], ![4, 0, 1, 5, 2, 3], by decide, by decide⟩,
  ⟨![1, 2, 5, 4, 3, 0], ![5, 0, 1, 4, 3, 2], by decide, by decide⟩,
  ⟨![1, 3, 0, 2, 5, 4], ![2, 0, 3, 1, 5, 4], by decide, by decide⟩,
  ⟨![1, 3, 4, 5, 2, 0], ![5, 0, 4, 1, 2, 3], by decide, by decide⟩,
  ⟨![1, 3, 5, 4, 0, 2], ![4, 0, 5, 1, 3, 2], by decide, by decide⟩,
  ⟨![1, 4, 0, 5, 2, 3], ![2, 0, 4, 5, 1, 3], by decide, by decide⟩,
  ⟨![1, 4, 3, 2, 5, 0], ![5, 0, 3, 2, 1, 4], by decide, by decide⟩,
  ⟨![1, 4, 5, 0, 3, 2], ![3, 0, 5, 4, 1, 2], by decide, by decide⟩,
  ⟨![1, 5, 0, 4, 3, 2], ![2, 0, 5, 4, 3, 1], by decide, by decide⟩,
  ⟨![1, 5, 3, 2, 0, 4], ![4, 0, 3, 2, 5, 1], by decide, by decide⟩,
  ⟨![1, 5, 4, 0, 2, 3], ![3, 0, 4, 5, 2, 1], by decide, by decide⟩,
  ⟨![2, 0, 3, 1, 5, 4], ![1, 3, 0, 2, 5, 4], by decide, by decide⟩,
  ⟨![2, 0, 4, 5, 1, 3], ![1, 4, 0, 5, 2, 3], by decide, by decide⟩,
  ⟨![2, 0, 5, 4, 3, 1], ![1, 5, 0, 4, 3, 2], by decide, by decide⟩,
  ⟨![2, 1, 0, 3, 5, 4], ![2, 1, 0, 3, 5, 4], by decide, by decide⟩,
  ⟨![2, 1, 0, 4, 3, 5], ![2, 1, 0, 4, 3, 5], by decide, by decide⟩,
  ⟨![2, 1, 0, 5, 4, 3], ![2, 1, 0, 5, 4, 3], by decide, by decide⟩,
  ⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩,
  ⟨![2, 3, 0, 4, 5, 1], ![2, 5, 0, 1, 3, 4], by decide, by decide⟩,
  ⟨![2, 3, 0, 5, 1, 4], ![2, 4, 0, 1, 5, 3], by decide, by decide⟩,
  ⟨![2, 3, 1, 0, 5, 4], ![3, 2, 0, 1, 5, 4], by decide, by decide⟩,
  ⟨![2, 3, 4, 1, 5, 0], ![5, 3, 0, 1, 2, 4], by decide, by decide⟩,
  ⟨![2, 3, 5, 1, 0, 4], ![4, 3, 0, 1, 5, 2], by decide, by decide⟩,
  ⟨![2, 4, 0, 1, 5, 3], ![2, 3, 0, 5, 1, 4], by decide, by decide⟩,
  ⟨![2, 4, 0, 3, 1, 5], ![2, 4, 0, 3, 1, 5], by decide, by decide⟩,
  ⟨![2, 4, 0, 5, 3, 1], ![2, 5, 0, 4, 1, 3], by decide, by decide⟩,
  ⟨![2, 4, 1, 5, 0, 3], ![4, 2, 0, 5, 1, 3], by decide, by decide⟩,
  ⟨![2, 4, 3, 5, 1, 0], ![5, 4, 0, 2, 1, 3], by decide, by decide⟩,
  ⟨![2, 4, 5, 0, 1, 3], ![3, 4, 0, 5, 1, 2], by decide, by decide⟩,
  ⟨![2, 5, 0, 1, 3, 4], ![2, 3, 0, 4, 5, 1], by decide, by decide⟩,
  ⟨![2, 5, 0, 3, 4, 1], ![2, 5, 0, 3, 4, 1], by decide, by decide⟩,
  ⟨![2, 5, 0, 4, 1, 3], ![2, 4, 0, 5, 3, 1], by decide, by decide⟩,
  ⟨![2, 5, 1, 4, 3, 0], ![5, 2, 0, 4, 3, 1], by decide, by decide⟩,
  ⟨![2, 5, 3, 4, 0, 1], ![4, 5, 0, 2, 3, 1], by decide, by decide⟩,
  ⟨![2, 5, 4, 0, 3, 1], ![3, 5, 0, 4, 2, 1], by decide, by decide⟩,
  ⟨![3, 0, 1, 2, 5, 4], ![1, 2, 3, 0, 5, 4], by decide, by decide⟩,
  ⟨![3, 0, 4, 5, 2, 1], ![1, 5, 4, 0, 2, 3], by decide, by decide⟩,
  ⟨![3, 0, 5, 4, 1, 2], ![1, 4, 5, 0, 3, 2], by decide, by decide⟩,
  ⟨![3, 1, 2, 0, 5, 4], ![3, 1, 2, 0, 5, 4], by decide, by decide⟩,
  ⟨![3, 1, 4, 0, 2, 5], ![3, 1, 4, 0, 2, 5], by decide, by decide⟩,
  ⟨![3, 1, 5, 0, 4, 2], ![3, 1, 5, 0, 4, 2], by decide, by decide⟩,
  ⟨![3, 2, 0, 1, 5, 4], ![2, 3, 1, 0, 5, 4], by decide, by decide⟩,
  ⟨![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 4, 5], by decide, by decide⟩,
  ⟨![3, 2, 1, 4, 5, 0], ![5, 2, 1, 0, 3, 4], by decide, by decide⟩,
  ⟨![3, 2, 1, 5, 0, 4], ![4, 2, 1, 0, 5, 3], by decide, by decide⟩,
  ⟨![3, 2, 4, 0, 5, 1], ![3, 5, 1, 0, 2, 4], by decide, by decide⟩,
  ⟨![3, 2, 5, 0, 1, 4], ![3, 4, 1, 0, 5, 2], by decide, by decide⟩,
  ⟨![3, 4, 0, 5, 1, 2], ![2, 4, 5, 0, 1, 3], by decide, by decide⟩,
  ⟨![3, 4, 1, 0, 5, 2], ![3, 2, 5, 0, 1, 4], by decide, by decide⟩,
  ⟨![3, 4, 2, 0, 1, 5], ![3, 4, 2, 0, 1, 5], by decide, by decide⟩,
  ⟨![3, 4, 5, 0, 2, 1], ![3, 5, 4, 0, 1, 2], by decide, by decide⟩,
  ⟨![3, 4, 5, 1, 0, 2], ![4, 3, 5, 0, 1, 2], by decide, by decide⟩,
  ⟨![3, 4, 5, 2, 1, 0], ![5, 4, 3, 0, 1, 2], by decide, by decide⟩,
  ⟨![3, 5, 0, 4, 2, 1], ![2, 5, 4, 0, 3, 1], by decide, by decide⟩,
  ⟨![3, 5, 1, 0, 2, 4], ![3, 2, 4, 0, 5, 1], by decide, by decide⟩,
  ⟨![3, 5, 2, 0, 4, 1], ![3, 5, 2, 0, 4, 1], by decide, by decide⟩,
  ⟨![3, 5, 4, 0, 1, 2], ![3, 4, 5, 0, 2, 1], by decide, by decide⟩,
  ⟨![3, 5, 4, 1, 2, 0], ![5, 3, 4, 0, 2, 1], by decide, by decide⟩,
  ⟨![3, 5, 4, 2, 0, 1], ![4, 5, 3, 0, 2, 1], by decide, by decide⟩,
  ⟨![4, 0, 1, 5, 2, 3], ![1, 2, 4, 5, 0, 3], by decide, by decide⟩,
  ⟨![4, 0, 3, 2, 5, 1], ![1, 5, 3, 2, 0, 4], by decide, by decide⟩,
  ⟨![4, 0, 5, 1, 3, 2], ![1, 3, 5, 4, 0, 2], by decide, by decide⟩,
  ⟨![4, 1, 2, 5, 0, 3], ![4, 1, 2, 5, 0, 3], by decide, by decide⟩,
  ⟨![4, 1, 3, 2, 0, 5], ![4, 1, 3, 2, 0, 5], by decide, by decide⟩,
  ⟨![4, 1, 5, 3, 0, 2], ![4, 1, 5, 3, 0, 2], by decide, by decide⟩,
  ⟨![4, 2, 0, 5, 1, 3], ![2, 4, 1, 5, 0, 3], by decide, by decide⟩,
  ⟨![4, 2, 1, 0, 5, 3], ![3, 2, 1, 5, 0, 4], by decide, by decide⟩,
  ⟨![4, 2, 1, 3, 0, 5], ![4, 2, 1, 3, 0, 5], by decide, by decide⟩,
  ⟨![4, 2, 1, 5, 3, 0], ![5, 2, 1, 4, 0, 3], by decide, by decide⟩,
  ⟨![4, 2, 3, 5, 0, 1], ![4, 5, 1, 2, 0, 3], by decide, by decide⟩,
  ⟨![4, 2, 5, 1, 0, 3], ![4, 3, 1, 5, 0, 2], by decide, by decide⟩,
  ⟨![4, 3, 0, 1, 5, 2], ![2, 3, 5, 1, 0, 4], by decide, by decide⟩,
  ⟨![4, 3, 1, 5, 0, 2], ![4, 2, 5, 1, 0, 3], by decide, by decide⟩,
  ⟨![4, 3, 2, 1, 0, 5], ![4, 3, 2, 1, 0, 5], by decide, by decide⟩,
  ⟨![4, 3, 5, 0, 1, 2], ![3, 4, 5, 1, 0, 2], by decide, by decide⟩,
  ⟨![4, 3, 5, 1, 2, 0], ![5, 3, 4, 1, 0, 2], by decide, by decide⟩,
  ⟨![4, 3, 5, 2, 0, 1], ![4, 5, 3, 1, 0, 2], by decide, by decide⟩,
  ⟨![4, 5, 0, 2, 3, 1], ![2, 5, 3, 4, 0, 1], by decide, by decide⟩,
  ⟨![4, 5, 1, 2, 0, 3], ![4, 2, 3, 5, 0, 1], by decide, by decide⟩,
  ⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩,
  ⟨![4, 5, 3, 0, 2, 1], ![3, 5, 4, 2, 0, 1], by decide, by decide⟩,
  ⟨![4, 5, 3, 1, 0, 2], ![4, 3, 5, 2, 0, 1], by decide, by decide⟩,
  ⟨![4, 5, 3, 2, 1, 0], ![5, 4, 3, 2, 0, 1], by decide, by decide⟩,
  ⟨![5, 0, 1, 4, 3, 2], ![1, 2, 5, 4, 3, 0], by decide, by decide⟩,
  ⟨![5, 0, 3, 2, 1, 4], ![1, 4, 3, 2, 5, 0], by decide, by decide⟩,
  ⟨![5, 0, 4, 1, 2, 3], ![1, 3, 4, 5, 2, 0], by decide, by decide⟩,
  ⟨![5, 1, 2, 4, 3, 0], ![5, 1, 2, 4, 3, 0], by decide, by decide⟩,
  ⟨![5, 1, 3, 2, 4, 0], ![5, 1, 3, 2, 4, 0], by decide, by decide⟩,
  ⟨![5, 1, 4, 3, 2, 0], ![5, 1, 4, 3, 2, 0], by decide, by decide⟩,
  ⟨![5, 2, 0, 4, 3, 1], ![2, 5, 1, 4, 3, 0], by decide, by decide⟩,
  ⟨![5, 2, 1, 0, 3, 4], ![3, 2, 1, 4, 5, 0], by decide, by decide⟩,
  ⟨![5, 2, 1, 3, 4, 0], ![5, 2, 1, 3, 4, 0], by decide, by decide⟩,
  ⟨![5, 2, 1, 4, 0, 3], ![4, 2, 1, 5, 3, 0], by decide, by decide⟩,
  ⟨![5, 2, 3, 4, 1, 0], ![5, 4, 1, 2, 3, 0], by decide, by decide⟩,
  ⟨![5, 2, 4, 1, 3, 0], ![5, 3, 1, 4, 2, 0], by decide, by decide⟩,
  ⟨![5, 3, 0, 1, 2, 4], ![2, 3, 4, 1, 5, 0], by decide, by decide⟩,
  ⟨![5, 3, 1, 4, 2, 0], ![5, 2, 4, 1, 3, 0], by decide, by decide⟩,
  ⟨![5, 3, 2, 1, 4, 0], ![5, 3, 2, 1, 4, 0], by decide, by decide⟩,
  ⟨![5, 3, 4, 0, 2, 1], ![3, 5, 4, 1, 2, 0], by decide, by decide⟩,
  ⟨![5, 3, 4, 1, 0, 2], ![4, 3, 5, 1, 2, 0], by decide, by decide⟩,
  ⟨![5, 3, 4, 2, 1, 0], ![5, 4, 3, 1, 2, 0], by decide, by decide⟩,
  ⟨![5, 4, 0, 2, 1, 3], ![2, 4, 3, 5, 1, 0], by decide, by decide⟩,
  ⟨![5, 4, 1, 2, 3, 0], ![5, 2, 3, 4, 1, 0], by decide, by decide⟩,
  ⟨![5, 4, 2, 3, 1, 0], ![5, 4, 2, 3, 1, 0], by decide, by decide⟩,
  ⟨![5, 4, 3, 0, 1, 2], ![3, 4, 5, 2, 1, 0], by decide, by decide⟩,
  ⟨![5, 4, 3, 1, 2, 0], ![5, 3, 4, 2, 1, 0], by decide, by decide⟩,
  ⟨![5, 4, 3, 2, 0, 1], ![4, 5, 3, 2, 1, 0], by decide, by decide⟩]

/-- Adjacency bitmasks: bit `j` of entry `i` is set iff `(Q6 i)⁻¹ * Q6 j` has an even cycle. -/
noncomputable def tbl6 : List ℕ := [
  24698399842560951664071557526774540632070,
  6936252488018582203360900407441580064773,
  11921363424019972969410024609512358379523,
  38708471541644682526891227611059370346496,
  43554312392234335445312902516574805558400,
  38707474909482449163933888169034618773760,
  23994145212325165020899289629219197555200,
  43290285806636042112616931407139051275280,
  23834639002970641613107950388513659232288,
  5567347555779421165316019718571600384064,
  15652981263983283748104332401287182188688,
  803394116690369537285681597052181626888,
  11921199785075832042197975034306118025792,
  2920333012768845745134223821628327887136,
  6851191618199440377197545237364133726216,
  43475275533636781139530919278418118059015,
  38707952316667317053032639638850046527751,
  38787467146019482611473289069411026092167,
  24623119322070440642556400042779282014287,
  9206986887985249215727067385528796201639,
  15202412290352398090565955904894306162967,
  9254444479116546790404142280176661764375,
  23951526836913986346592828352499265700391,
  11801603113419829579317927922461692961871,
  15166245349412954783691613275810463105703,
  23947230211519645230483723415315572396055,
  7212103636083730580112961280036483408975,
  9254122204321274535582451417491754469830,
  15201089132753952249089405646734613294853,
  23939067399291286084401199980897215476867,
  9196355302178472283148046912355672265278,
  38340762049349998713438399866298997830677,
  14996111091928996611489869969375222640163,
  11121042013840206239774906429187972665469,
  9446994881763900017061589424321779003542,
  1767596909439583392180323740610458108363,
  24628762543969120369299721982802023940731,
  2850854518599179883436067371703868100390,
  24543849759784369311623811005793474578893,
  15090321336444464242229428949409325126206,
  24224729034054694482370382534443422191741,
  9071463285452580446442907314775164191355,
  38788300514454386299448835190016386012096,
  38707789038662256738683429399682282975808,
  43474114771124559889518839188985905421888,
  6978870566037938678151913814448332902985,
  15090160916244787481724027995611490819682,
  24166845667418096850386246207750413316692,
  11689387460580130549308412670164406369793,
  38230022974198147183555408585375011446548,
  8890857862454280667546036793675593642658,
  11009155818240184708969386248956883071572,
  5642627778907356318999358478468775023202,
  24224573381717098050142890334333845410761,
  24176149699229578589924162910167853691330,
  24415641644200911950190983400708639857108,
  2946548679380968894053042583298323084361,
  24851164188641830606099979221439984574050,
  7007563118831920521508843020116415812180,
  11027152281804129397403349689042193126345,
  5625143742563707637468581080797224079300,
  3083727328756915549647861457245530801122,
  11622645155646693672468489532151139544649,
  15105869670314087395198232457003663116742,
  8892350648867761460195705555355709868493,
  38247918225410057307540743242747182399947,
  24021677368058587760360546751153181050936,
  23866467779162281543935719852216452544520,
  43230706798229922608961319222545617079816,
  7151893484567826850890914210271979896321,
  11921882950872495839093603889415467092041,
  23995756525334800252463512276787192024738,
  8975769240701990496212645492164755552532,
  15020805653706899145496027176625578069772,
  38305843854448262666752715851755424151690,
  2852347186482517965273482608153484162121,
  1718010511937189433728854878931103086730,
  878674954265945659233824343967551539468,
  38162849820915744492081036711963677935737,
  38136034163252721212116174333938078576700,
  38126470074233566500109320094358105735866,
  7476284570680261264224531864054640553545,
  25172940655763565327599007849115350355724,
  12246278827328275160975304923833177360522,
  2031934958114689812963496477853486401657,
  1351834933243323684570788447651356970554,
  3395203649935755715944404099577043196220,
  24908593267024579664971563150424619888389,
  2948041665044600951202053076275308826406,
  25104558068465229882571823415669713088035,
  6933116299605583486018470877111997964600,
  2845052092702363468794778002811552592160,
  12245445505907848671134698272523446985184,
  11084747817590801993265499968589502345666,
  24724456243856908086139703398628191467796,
  11920885988606916747497351482685852361506,
  5565673759712374651266774343550641939913,
  3130533255831554165071625835529429363172,
  7406614330732555229559084793927921661217,
  24545342500973405645559136262881013494434,
  11595170113942012955173780372019122369825,
  6819362876934881049526258537485400877348,
  1963427793191881609866892203094687871036,
  1281975175057263346775563480926020936825,
  3326491389248813984368688222697549964090,
  43067735404100529207991560970579337069538,
  43008522128110881435338885514631634790884,
  43229546196991420370928466493462451889441,
  42924780553716150757272475383003404802364,
  42897759800318240280512071437101138944826,
  42886557541746835422822345256852347388409,
  5623316097726544660877798228513972581507,
  14983403431945637784195048111146820759702,
  1085988557349837204243193195705125729301,
  11231644670629570180757377392143074591928,
  8873926269438410359279577227701830848144,
  1587098956852623823209060012843403445712,
  23937403022795049186960605854946944323524,
  5564175825532440531531056855177538981538,
  11229508337766462784655493499556310094996,
  23995255265430424438296273361431803504073,
  23862719146822244039991746086051112338898,
  2840604802984279059042628392766695943825,
  1026752205307540113080367320068784004884,
  2898268105404259848876398353211724279441,
  1448952383214861333887120283655231128722,
  38159975880521217173839201328891794263610,
  38134307720383309239368456483034233021561,
  38122954885164785468691292973677564105916,
  10903877892928803188721424582636221274580,
  5491297836641241778240530076536776213970,
  21804705350209236458936112921775655658641,
  1957002609833934511120899071793613750970,
  1276752008341446209017496755475833918652,
  3321909471204000967376156565440230294009]

/-- `Q6 i` is the `i`-th listed permutation. -/
noncomputable def Q6 (i : ℕ) : Perm (Fin 6) := Q6L.getD i 1

/-- Table adjacency. -/
noncomputable def adj6 (v w : ℕ) : Bool := (tbl6.getD v 0).testBit w

/-! ### Exhaustive clique search with fuel -/

/-- `noC adj f l k = true` certifies that `l` contains no `adj`-clique of size `k`
(as a sublist, adjacency read left to right). -/
def noC (adj : ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => false
  | f + 1, l, k + 1 =>
    if l.length < k + 1 then true else
    match l with
    | [] => true
    | v :: r => noC adj f (r.filter (adj v)) k && noC adj f r (k + 1)

theorem noC_sound (adj : ℕ → ℕ → Bool) : ∀ (f : ℕ) (l : List ℕ) (k : ℕ), noC adj f l k = true →
    ∀ S : List ℕ, S.Sublist l → S.Pairwise (fun a b => adj a b = true) → S.length ≠ k := by
  intro f
  induction f with
  | zero => intro l k h; simp [noC] at h
  | succ f ih =>
    intro l k h S hS hP hlen
    cases k with
    | zero => simp [noC] at h
    | succ k =>
      by_cases hl : l.length < k + 1
      · have := hS.length_le; omega
      · cases l with
        | nil => simp at hl
        | cons v r =>
          rw [noC] at h
          simp only [hl, ↓reduceIte, Bool.and_eq_true] at h
          rcases List.sublist_cons_iff.1 hS with hS' | ⟨S', rfl, hS'⟩
          · exact ih r (k + 1) h.2 S hS' hP hlen
          · have hP' := List.pairwise_cons.1 hP
            have hsub : S'.Sublist (r.filter (adj v)) := by
              have := hS'.filter (adj v)
              rwa [List.filter_eq_self.2 (fun a ha => hP'.1 a ha)] at this
            exact ih _ k h.1 S' hsub hP'.2 (by simpa using hlen)

/-! ### Kernel checks -/

/-- Rows `s, …, s+k-1` of the table agree with `condE`. -/
noncomputable def rowsOk : ℕ → ℕ → Bool
  | _, 0 => true
  | s, k + 1 => (List.range 135).all (fun j => adj6 s j == decide (condE ((Q6 s)⁻¹ * Q6 j))) &&
      rowsOk (s + 1) k

lemma rowsOk_spec {s k : ℕ} (h : rowsOk s k = true) : ∀ i, s ≤ i → i < s + k → ∀ j < 135,
    adj6 i j = decide (condE ((Q6 i)⁻¹ * Q6 j)) := by
  induction k generalizing s with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    intro i h1 h2 j hj
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1 j hj
    · exact ih h.2 i hlt (by omega) j hj

set_option maxRecDepth 100000 in
theorem rows6_0 : rowsOk 0 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_1 : rowsOk 5 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_2 : rowsOk 10 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_3 : rowsOk 15 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_4 : rowsOk 20 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_5 : rowsOk 25 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_6 : rowsOk 30 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_7 : rowsOk 35 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_8 : rowsOk 40 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_9 : rowsOk 45 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_10 : rowsOk 50 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_11 : rowsOk 55 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_12 : rowsOk 60 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_13 : rowsOk 65 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_14 : rowsOk 70 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_15 : rowsOk 75 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_16 : rowsOk 80 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_17 : rowsOk 85 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_18 : rowsOk 90 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_19 : rowsOk 95 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_20 : rowsOk 100 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_21 : rowsOk 105 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_22 : rowsOk 110 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_23 : rowsOk 115 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_24 : rowsOk 120 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_25 : rowsOk 125 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows6_26 : rowsOk 130 5 = true := by decide +kernel

theorem adj6_spec (i j : ℕ) (hi : i < 135) (hj : j < 135) :
    adj6 i j = decide (condE ((Q6 i)⁻¹ * Q6 j)) := by
  by_cases h0 : i < 5
  · exact rowsOk_spec rows6_0 i (by omega) (by omega) j hj
  by_cases h1 : i < 10
  · exact rowsOk_spec rows6_1 i (by omega) (by omega) j hj
  by_cases h2 : i < 15
  · exact rowsOk_spec rows6_2 i (by omega) (by omega) j hj
  by_cases h3 : i < 20
  · exact rowsOk_spec rows6_3 i (by omega) (by omega) j hj
  by_cases h4 : i < 25
  · exact rowsOk_spec rows6_4 i (by omega) (by omega) j hj
  by_cases h5 : i < 30
  · exact rowsOk_spec rows6_5 i (by omega) (by omega) j hj
  by_cases h6 : i < 35
  · exact rowsOk_spec rows6_6 i (by omega) (by omega) j hj
  by_cases h7 : i < 40
  · exact rowsOk_spec rows6_7 i (by omega) (by omega) j hj
  by_cases h8 : i < 45
  · exact rowsOk_spec rows6_8 i (by omega) (by omega) j hj
  by_cases h9 : i < 50
  · exact rowsOk_spec rows6_9 i (by omega) (by omega) j hj
  by_cases h10 : i < 55
  · exact rowsOk_spec rows6_10 i (by omega) (by omega) j hj
  by_cases h11 : i < 60
  · exact rowsOk_spec rows6_11 i (by omega) (by omega) j hj
  by_cases h12 : i < 65
  · exact rowsOk_spec rows6_12 i (by omega) (by omega) j hj
  by_cases h13 : i < 70
  · exact rowsOk_spec rows6_13 i (by omega) (by omega) j hj
  by_cases h14 : i < 75
  · exact rowsOk_spec rows6_14 i (by omega) (by omega) j hj
  by_cases h15 : i < 80
  · exact rowsOk_spec rows6_15 i (by omega) (by omega) j hj
  by_cases h16 : i < 85
  · exact rowsOk_spec rows6_16 i (by omega) (by omega) j hj
  by_cases h17 : i < 90
  · exact rowsOk_spec rows6_17 i (by omega) (by omega) j hj
  by_cases h18 : i < 95
  · exact rowsOk_spec rows6_18 i (by omega) (by omega) j hj
  by_cases h19 : i < 100
  · exact rowsOk_spec rows6_19 i (by omega) (by omega) j hj
  by_cases h20 : i < 105
  · exact rowsOk_spec rows6_20 i (by omega) (by omega) j hj
  by_cases h21 : i < 110
  · exact rowsOk_spec rows6_21 i (by omega) (by omega) j hj
  by_cases h22 : i < 115
  · exact rowsOk_spec rows6_22 i (by omega) (by omega) j hj
  by_cases h23 : i < 120
  · exact rowsOk_spec rows6_23 i (by omega) (by omega) j hj
  by_cases h24 : i < 125
  · exact rowsOk_spec rows6_24 i (by omega) (by omega) j hj
  by_cases h25 : i < 130
  · exact rowsOk_spec rows6_25 i (by omega) (by omega) j hj
  exact rowsOk_spec rows6_26 i (by omega) (by omega) j hj

/-- `code g` encodes `g` in base `6`. -/
def code6 (g : Perm (Fin 6)) : ℕ :=
  (g 0).val + 6 * (g 1).val + 36 * (g 2).val + 216 * (g 3).val + 1296 * (g 4).val +
    7776 * (g 5).val

/-- The codes of `Q6L`, in order. -/
def codes6 : List ℕ := [38130, 27150, 20490, 38280, 43680, 29640, 37890, 41850, 21150, 25800, 40740, 17700, 12630, 13530, 11190, 38305, 43705, 29665, 44605, 23005, 34885, 30385, 42265, 20665, 35605, 21565, 26965, 37705, 24565, 4945, 38035, 3835, 16615, 27025, 7045, 19645, 20335, 31675, 26095, 37910, 25850, 12710, 38240, 43640, 29600, 44300, 15140, 33500, 37640, 6860, 31520, 30050, 40850, 12770, 24470, 2510, 24830, 35240, 13640, 25520, 4820, 8780, 11840, 38055, 11595, 17895, 37665, 41625, 20925, 37815, 44115, 7395, 32235, 14415, 32595, 17955, 22095, 40275, 10575, 15975, 1935, 11265, 33765, 13065, 17025, 2985, 8385, 27040, 14800, 19840, 24490, 39430, 16390, 25720, 29860, 39580, 5020, 8980, 23740, 22270, 16690, 39190, 17050, 3010, 8410, 12130, 23830, 8530, 10510, 15910, 1870, 20345, 32945, 26285, 4835, 5735, 3395, 12545, 35045, 5885, 24245, 2285, 4265, 33935, 3515, 5495, 10535, 15935, 1895, 25085, 4385, 2045, 16985, 2945, 8345]

lemma mem_of_Q6 {g : Perm (Fin 6)} {i : ℕ} (h : Q6 i = g) (hg : g ≠ 1) : g ∈ Q6L := by
  unfold Q6 at h
  by_cases hi : i < Q6L.length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]; exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact absurd h.symm hg

set_option maxRecDepth 100000 in
theorem Q6c_0 : ∀ g : Perm (Fin 6), g 0 = 0 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Q6c_1 : ∀ g : Perm (Fin 6), g 0 = 1 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Q6c_2 : ∀ g : Perm (Fin 6), g 0 = 2 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Q6c_3 : ∀ g : Perm (Fin 6), g 0 = 3 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Q6c_4 : ∀ g : Perm (Fin 6), g 0 = 4 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Q6c_5 : ∀ g : Perm (Fin 6), g 0 = 5 → Perm.sign g = 1 → condE g →
    Q6 (codes6.idxOf (code6 g)) = g := by
  decide +kernel

lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

/-- Completeness of the list (all `720` permutations, by the kernel, split by `g 0`). -/
theorem Q6_complete (g : Perm (Fin 6)) (hs : Perm.sign g = 1) (hc : condE g) :
    Q6 (codes6.idxOf (code6 g)) = g := by
  rcases fin6_cases (g 0) with h | h | h | h | h | h
  · exact Q6c_0 g h hs hc
  · exact Q6c_1 g h hs hc
  · exact Q6c_2 g h hs hc
  · exact Q6c_3 g h hs hc
  · exact Q6c_4 g h hs hc
  · exact Q6c_5 g h hs hc

lemma condE_ne_one {g : Perm (Fin 6)} (h : condE g) : g ≠ 1 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h
  exact hx (by simp)

theorem mem_Q6L (g : Perm (Fin 6)) (hs : Perm.sign g = 1) (hc : condE g) : g ∈ Q6L :=
  mem_of_Q6 (Q6_complete g hs hc) (condE_ne_one hc)

lemma noC_cons (adj : ℕ → ℕ → Bool) (f v : ℕ) (r : List ℕ) (k : ℕ)
    (h1 : noC adj f (r.filter (adj v)) k = true) (h2 : noC adj f r (k + 1) = true) :
    noC adj (f + 1) (v :: r) (k + 1) = true := by
  rw [noC]
  split_ifs
  · rfl
  · simp [h1, h2]

set_option maxRecDepth 100000 in
theorem srch6_0 : noC adj6 135 ((List.range' 1 134).filter (adj6 0)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_1 : noC adj6 134 ((List.range' 2 133).filter (adj6 1)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_2 : noC adj6 133 ((List.range' 3 132).filter (adj6 2)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_3 : noC adj6 132 ((List.range' 4 131).filter (adj6 3)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_4 : noC adj6 131 ((List.range' 5 130).filter (adj6 4)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_5 : noC adj6 130 ((List.range' 6 129).filter (adj6 5)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_6 : noC adj6 129 ((List.range' 7 128).filter (adj6 6)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_7 : noC adj6 128 ((List.range' 8 127).filter (adj6 7)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_8 : noC adj6 127 ((List.range' 9 126).filter (adj6 8)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_9 : noC adj6 126 ((List.range' 10 125).filter (adj6 9)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_10 : noC adj6 125 ((List.range' 11 124).filter (adj6 10)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_11 : noC adj6 124 ((List.range' 12 123).filter (adj6 11)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_12 : noC adj6 123 ((List.range' 13 122).filter (adj6 12)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_13 : noC adj6 122 ((List.range' 14 121).filter (adj6 13)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_14 : noC adj6 121 ((List.range' 15 120).filter (adj6 14)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_15 : noC adj6 120 ((List.range' 16 119).filter (adj6 15)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_16 : noC adj6 119 ((List.range' 17 118).filter (adj6 16)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_17 : noC adj6 118 ((List.range' 18 117).filter (adj6 17)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_18 : noC adj6 117 ((List.range' 19 116).filter (adj6 18)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_19 : noC adj6 116 ((List.range' 20 115).filter (adj6 19)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_20 : noC adj6 115 ((List.range' 21 114).filter (adj6 20)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_21 : noC adj6 114 ((List.range' 22 113).filter (adj6 21)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_22 : noC adj6 113 ((List.range' 23 112).filter (adj6 22)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_23 : noC adj6 112 ((List.range' 24 111).filter (adj6 23)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_24 : noC adj6 111 ((List.range' 25 110).filter (adj6 24)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_25 : noC adj6 110 ((List.range' 26 109).filter (adj6 25)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_26 : noC adj6 109 ((List.range' 27 108).filter (adj6 26)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_27 : noC adj6 108 ((List.range' 28 107).filter (adj6 27)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_28 : noC adj6 107 ((List.range' 29 106).filter (adj6 28)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_29 : noC adj6 106 ((List.range' 30 105).filter (adj6 29)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_30 : noC adj6 105 ((List.range' 31 104).filter (adj6 30)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_31 : noC adj6 104 ((List.range' 32 103).filter (adj6 31)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_32 : noC adj6 103 ((List.range' 33 102).filter (adj6 32)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_33 : noC adj6 102 ((List.range' 34 101).filter (adj6 33)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_34 : noC adj6 101 ((List.range' 35 100).filter (adj6 34)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_35 : noC adj6 100 ((List.range' 36 99).filter (adj6 35)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_36 : noC adj6 99 ((List.range' 37 98).filter (adj6 36)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_37 : noC adj6 98 ((List.range' 38 97).filter (adj6 37)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_38 : noC adj6 97 ((List.range' 39 96).filter (adj6 38)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_39 : noC adj6 96 ((List.range' 40 95).filter (adj6 39)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_40 : noC adj6 95 ((List.range' 41 94).filter (adj6 40)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_41 : noC adj6 94 ((List.range' 42 93).filter (adj6 41)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_42 : noC adj6 93 ((List.range' 43 92).filter (adj6 42)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_43 : noC adj6 92 ((List.range' 44 91).filter (adj6 43)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_44 : noC adj6 91 ((List.range' 45 90).filter (adj6 44)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_45 : noC adj6 90 ((List.range' 46 89).filter (adj6 45)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_46 : noC adj6 89 ((List.range' 47 88).filter (adj6 46)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_47 : noC adj6 88 ((List.range' 48 87).filter (adj6 47)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_48 : noC adj6 87 ((List.range' 49 86).filter (adj6 48)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_49 : noC adj6 86 ((List.range' 50 85).filter (adj6 49)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_50 : noC adj6 85 ((List.range' 51 84).filter (adj6 50)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_51 : noC adj6 84 ((List.range' 52 83).filter (adj6 51)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_52 : noC adj6 83 ((List.range' 53 82).filter (adj6 52)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_53 : noC adj6 82 ((List.range' 54 81).filter (adj6 53)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_54 : noC adj6 81 ((List.range' 55 80).filter (adj6 54)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_55 : noC adj6 80 ((List.range' 56 79).filter (adj6 55)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_56 : noC adj6 79 ((List.range' 57 78).filter (adj6 56)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_57 : noC adj6 78 ((List.range' 58 77).filter (adj6 57)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_58 : noC adj6 77 ((List.range' 59 76).filter (adj6 58)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_59 : noC adj6 76 ((List.range' 60 75).filter (adj6 59)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_60 : noC adj6 75 ((List.range' 61 74).filter (adj6 60)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_61 : noC adj6 74 ((List.range' 62 73).filter (adj6 61)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_62 : noC adj6 73 ((List.range' 63 72).filter (adj6 62)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_63 : noC adj6 72 ((List.range' 64 71).filter (adj6 63)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_64 : noC adj6 71 ((List.range' 65 70).filter (adj6 64)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_65 : noC adj6 70 ((List.range' 66 69).filter (adj6 65)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_66 : noC adj6 69 ((List.range' 67 68).filter (adj6 66)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_67 : noC adj6 68 ((List.range' 68 67).filter (adj6 67)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_68 : noC adj6 67 ((List.range' 69 66).filter (adj6 68)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_69 : noC adj6 66 ((List.range' 70 65).filter (adj6 69)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_70 : noC adj6 65 ((List.range' 71 64).filter (adj6 70)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_71 : noC adj6 64 ((List.range' 72 63).filter (adj6 71)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_72 : noC adj6 63 ((List.range' 73 62).filter (adj6 72)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_73 : noC adj6 62 ((List.range' 74 61).filter (adj6 73)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_74 : noC adj6 61 ((List.range' 75 60).filter (adj6 74)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_75 : noC adj6 60 ((List.range' 76 59).filter (adj6 75)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_76 : noC adj6 59 ((List.range' 77 58).filter (adj6 76)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_77 : noC adj6 58 ((List.range' 78 57).filter (adj6 77)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_78 : noC adj6 57 ((List.range' 79 56).filter (adj6 78)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_79 : noC adj6 56 ((List.range' 80 55).filter (adj6 79)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_80 : noC adj6 55 ((List.range' 81 54).filter (adj6 80)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_81 : noC adj6 54 ((List.range' 82 53).filter (adj6 81)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_82 : noC adj6 53 ((List.range' 83 52).filter (adj6 82)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_83 : noC adj6 52 ((List.range' 84 51).filter (adj6 83)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_84 : noC adj6 51 ((List.range' 85 50).filter (adj6 84)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_85 : noC adj6 50 ((List.range' 86 49).filter (adj6 85)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_86 : noC adj6 49 ((List.range' 87 48).filter (adj6 86)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_87 : noC adj6 48 ((List.range' 88 47).filter (adj6 87)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_88 : noC adj6 47 ((List.range' 89 46).filter (adj6 88)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_89 : noC adj6 46 ((List.range' 90 45).filter (adj6 89)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_90 : noC adj6 45 ((List.range' 91 44).filter (adj6 90)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_91 : noC adj6 44 ((List.range' 92 43).filter (adj6 91)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_92 : noC adj6 43 ((List.range' 93 42).filter (adj6 92)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_93 : noC adj6 42 ((List.range' 94 41).filter (adj6 93)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_94 : noC adj6 41 ((List.range' 95 40).filter (adj6 94)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_95 : noC adj6 40 ((List.range' 96 39).filter (adj6 95)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_96 : noC adj6 39 ((List.range' 97 38).filter (adj6 96)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_97 : noC adj6 38 ((List.range' 98 37).filter (adj6 97)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_98 : noC adj6 37 ((List.range' 99 36).filter (adj6 98)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_99 : noC adj6 36 ((List.range' 100 35).filter (adj6 99)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_100 : noC adj6 35 ((List.range' 101 34).filter (adj6 100)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_101 : noC adj6 34 ((List.range' 102 33).filter (adj6 101)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_102 : noC adj6 33 ((List.range' 103 32).filter (adj6 102)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_103 : noC adj6 32 ((List.range' 104 31).filter (adj6 103)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_104 : noC adj6 31 ((List.range' 105 30).filter (adj6 104)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_105 : noC adj6 30 ((List.range' 106 29).filter (adj6 105)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_106 : noC adj6 29 ((List.range' 107 28).filter (adj6 106)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_107 : noC adj6 28 ((List.range' 108 27).filter (adj6 107)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_108 : noC adj6 27 ((List.range' 109 26).filter (adj6 108)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_109 : noC adj6 26 ((List.range' 110 25).filter (adj6 109)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_110 : noC adj6 25 ((List.range' 111 24).filter (adj6 110)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_111 : noC adj6 24 ((List.range' 112 23).filter (adj6 111)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_112 : noC adj6 23 ((List.range' 113 22).filter (adj6 112)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_113 : noC adj6 22 ((List.range' 114 21).filter (adj6 113)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_114 : noC adj6 21 ((List.range' 115 20).filter (adj6 114)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_115 : noC adj6 20 ((List.range' 116 19).filter (adj6 115)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_116 : noC adj6 19 ((List.range' 117 18).filter (adj6 116)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_117 : noC adj6 18 ((List.range' 118 17).filter (adj6 117)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_118 : noC adj6 17 ((List.range' 119 16).filter (adj6 118)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_119 : noC adj6 16 ((List.range' 120 15).filter (adj6 119)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_120 : noC adj6 15 ((List.range' 121 14).filter (adj6 120)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_121 : noC adj6 14 ((List.range' 122 13).filter (adj6 121)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_122 : noC adj6 13 ((List.range' 123 12).filter (adj6 122)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_123 : noC adj6 12 ((List.range' 124 11).filter (adj6 123)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_124 : noC adj6 11 ((List.range' 125 10).filter (adj6 124)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_125 : noC adj6 10 ((List.range' 126 9).filter (adj6 125)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_126 : noC adj6 9 ((List.range' 127 8).filter (adj6 126)) 7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem srch6_127 : noC adj6 8 ((List.range' 128 7).filter (adj6 127)) 7 = true := by
  decide +kernel

theorem tail6_128 : noC adj6 8 (List.range' 128 7) 8 = true := by decide +kernel
theorem tail6_127 : noC adj6 9 (List.range' 127 8) 8 = true :=
  noC_cons adj6 8 127 (List.range' 128 7) 7 srch6_127 tail6_128
theorem tail6_126 : noC adj6 10 (List.range' 126 9) 8 = true :=
  noC_cons adj6 9 126 (List.range' 127 8) 7 srch6_126 tail6_127
theorem tail6_125 : noC adj6 11 (List.range' 125 10) 8 = true :=
  noC_cons adj6 10 125 (List.range' 126 9) 7 srch6_125 tail6_126
theorem tail6_124 : noC adj6 12 (List.range' 124 11) 8 = true :=
  noC_cons adj6 11 124 (List.range' 125 10) 7 srch6_124 tail6_125
theorem tail6_123 : noC adj6 13 (List.range' 123 12) 8 = true :=
  noC_cons adj6 12 123 (List.range' 124 11) 7 srch6_123 tail6_124
theorem tail6_122 : noC adj6 14 (List.range' 122 13) 8 = true :=
  noC_cons adj6 13 122 (List.range' 123 12) 7 srch6_122 tail6_123
theorem tail6_121 : noC adj6 15 (List.range' 121 14) 8 = true :=
  noC_cons adj6 14 121 (List.range' 122 13) 7 srch6_121 tail6_122
theorem tail6_120 : noC adj6 16 (List.range' 120 15) 8 = true :=
  noC_cons adj6 15 120 (List.range' 121 14) 7 srch6_120 tail6_121
theorem tail6_119 : noC adj6 17 (List.range' 119 16) 8 = true :=
  noC_cons adj6 16 119 (List.range' 120 15) 7 srch6_119 tail6_120
theorem tail6_118 : noC adj6 18 (List.range' 118 17) 8 = true :=
  noC_cons adj6 17 118 (List.range' 119 16) 7 srch6_118 tail6_119
theorem tail6_117 : noC adj6 19 (List.range' 117 18) 8 = true :=
  noC_cons adj6 18 117 (List.range' 118 17) 7 srch6_117 tail6_118
theorem tail6_116 : noC adj6 20 (List.range' 116 19) 8 = true :=
  noC_cons adj6 19 116 (List.range' 117 18) 7 srch6_116 tail6_117
theorem tail6_115 : noC adj6 21 (List.range' 115 20) 8 = true :=
  noC_cons adj6 20 115 (List.range' 116 19) 7 srch6_115 tail6_116
theorem tail6_114 : noC adj6 22 (List.range' 114 21) 8 = true :=
  noC_cons adj6 21 114 (List.range' 115 20) 7 srch6_114 tail6_115
theorem tail6_113 : noC adj6 23 (List.range' 113 22) 8 = true :=
  noC_cons adj6 22 113 (List.range' 114 21) 7 srch6_113 tail6_114
theorem tail6_112 : noC adj6 24 (List.range' 112 23) 8 = true :=
  noC_cons adj6 23 112 (List.range' 113 22) 7 srch6_112 tail6_113
theorem tail6_111 : noC adj6 25 (List.range' 111 24) 8 = true :=
  noC_cons adj6 24 111 (List.range' 112 23) 7 srch6_111 tail6_112
theorem tail6_110 : noC adj6 26 (List.range' 110 25) 8 = true :=
  noC_cons adj6 25 110 (List.range' 111 24) 7 srch6_110 tail6_111
theorem tail6_109 : noC adj6 27 (List.range' 109 26) 8 = true :=
  noC_cons adj6 26 109 (List.range' 110 25) 7 srch6_109 tail6_110
theorem tail6_108 : noC adj6 28 (List.range' 108 27) 8 = true :=
  noC_cons adj6 27 108 (List.range' 109 26) 7 srch6_108 tail6_109
theorem tail6_107 : noC adj6 29 (List.range' 107 28) 8 = true :=
  noC_cons adj6 28 107 (List.range' 108 27) 7 srch6_107 tail6_108
theorem tail6_106 : noC adj6 30 (List.range' 106 29) 8 = true :=
  noC_cons adj6 29 106 (List.range' 107 28) 7 srch6_106 tail6_107
theorem tail6_105 : noC adj6 31 (List.range' 105 30) 8 = true :=
  noC_cons adj6 30 105 (List.range' 106 29) 7 srch6_105 tail6_106
theorem tail6_104 : noC adj6 32 (List.range' 104 31) 8 = true :=
  noC_cons adj6 31 104 (List.range' 105 30) 7 srch6_104 tail6_105
theorem tail6_103 : noC adj6 33 (List.range' 103 32) 8 = true :=
  noC_cons adj6 32 103 (List.range' 104 31) 7 srch6_103 tail6_104
theorem tail6_102 : noC adj6 34 (List.range' 102 33) 8 = true :=
  noC_cons adj6 33 102 (List.range' 103 32) 7 srch6_102 tail6_103
theorem tail6_101 : noC adj6 35 (List.range' 101 34) 8 = true :=
  noC_cons adj6 34 101 (List.range' 102 33) 7 srch6_101 tail6_102
theorem tail6_100 : noC adj6 36 (List.range' 100 35) 8 = true :=
  noC_cons adj6 35 100 (List.range' 101 34) 7 srch6_100 tail6_101
theorem tail6_99 : noC adj6 37 (List.range' 99 36) 8 = true :=
  noC_cons adj6 36 99 (List.range' 100 35) 7 srch6_99 tail6_100
theorem tail6_98 : noC adj6 38 (List.range' 98 37) 8 = true :=
  noC_cons adj6 37 98 (List.range' 99 36) 7 srch6_98 tail6_99
theorem tail6_97 : noC adj6 39 (List.range' 97 38) 8 = true :=
  noC_cons adj6 38 97 (List.range' 98 37) 7 srch6_97 tail6_98
theorem tail6_96 : noC adj6 40 (List.range' 96 39) 8 = true :=
  noC_cons adj6 39 96 (List.range' 97 38) 7 srch6_96 tail6_97
theorem tail6_95 : noC adj6 41 (List.range' 95 40) 8 = true :=
  noC_cons adj6 40 95 (List.range' 96 39) 7 srch6_95 tail6_96
theorem tail6_94 : noC adj6 42 (List.range' 94 41) 8 = true :=
  noC_cons adj6 41 94 (List.range' 95 40) 7 srch6_94 tail6_95
theorem tail6_93 : noC adj6 43 (List.range' 93 42) 8 = true :=
  noC_cons adj6 42 93 (List.range' 94 41) 7 srch6_93 tail6_94
theorem tail6_92 : noC adj6 44 (List.range' 92 43) 8 = true :=
  noC_cons adj6 43 92 (List.range' 93 42) 7 srch6_92 tail6_93
theorem tail6_91 : noC adj6 45 (List.range' 91 44) 8 = true :=
  noC_cons adj6 44 91 (List.range' 92 43) 7 srch6_91 tail6_92
theorem tail6_90 : noC adj6 46 (List.range' 90 45) 8 = true :=
  noC_cons adj6 45 90 (List.range' 91 44) 7 srch6_90 tail6_91
theorem tail6_89 : noC adj6 47 (List.range' 89 46) 8 = true :=
  noC_cons adj6 46 89 (List.range' 90 45) 7 srch6_89 tail6_90
theorem tail6_88 : noC adj6 48 (List.range' 88 47) 8 = true :=
  noC_cons adj6 47 88 (List.range' 89 46) 7 srch6_88 tail6_89
theorem tail6_87 : noC adj6 49 (List.range' 87 48) 8 = true :=
  noC_cons adj6 48 87 (List.range' 88 47) 7 srch6_87 tail6_88
theorem tail6_86 : noC adj6 50 (List.range' 86 49) 8 = true :=
  noC_cons adj6 49 86 (List.range' 87 48) 7 srch6_86 tail6_87
theorem tail6_85 : noC adj6 51 (List.range' 85 50) 8 = true :=
  noC_cons adj6 50 85 (List.range' 86 49) 7 srch6_85 tail6_86
theorem tail6_84 : noC adj6 52 (List.range' 84 51) 8 = true :=
  noC_cons adj6 51 84 (List.range' 85 50) 7 srch6_84 tail6_85
theorem tail6_83 : noC adj6 53 (List.range' 83 52) 8 = true :=
  noC_cons adj6 52 83 (List.range' 84 51) 7 srch6_83 tail6_84
theorem tail6_82 : noC adj6 54 (List.range' 82 53) 8 = true :=
  noC_cons adj6 53 82 (List.range' 83 52) 7 srch6_82 tail6_83
theorem tail6_81 : noC adj6 55 (List.range' 81 54) 8 = true :=
  noC_cons adj6 54 81 (List.range' 82 53) 7 srch6_81 tail6_82
theorem tail6_80 : noC adj6 56 (List.range' 80 55) 8 = true :=
  noC_cons adj6 55 80 (List.range' 81 54) 7 srch6_80 tail6_81
theorem tail6_79 : noC adj6 57 (List.range' 79 56) 8 = true :=
  noC_cons adj6 56 79 (List.range' 80 55) 7 srch6_79 tail6_80
theorem tail6_78 : noC adj6 58 (List.range' 78 57) 8 = true :=
  noC_cons adj6 57 78 (List.range' 79 56) 7 srch6_78 tail6_79
theorem tail6_77 : noC adj6 59 (List.range' 77 58) 8 = true :=
  noC_cons adj6 58 77 (List.range' 78 57) 7 srch6_77 tail6_78
theorem tail6_76 : noC adj6 60 (List.range' 76 59) 8 = true :=
  noC_cons adj6 59 76 (List.range' 77 58) 7 srch6_76 tail6_77
theorem tail6_75 : noC adj6 61 (List.range' 75 60) 8 = true :=
  noC_cons adj6 60 75 (List.range' 76 59) 7 srch6_75 tail6_76
theorem tail6_74 : noC adj6 62 (List.range' 74 61) 8 = true :=
  noC_cons adj6 61 74 (List.range' 75 60) 7 srch6_74 tail6_75
theorem tail6_73 : noC adj6 63 (List.range' 73 62) 8 = true :=
  noC_cons adj6 62 73 (List.range' 74 61) 7 srch6_73 tail6_74
theorem tail6_72 : noC adj6 64 (List.range' 72 63) 8 = true :=
  noC_cons adj6 63 72 (List.range' 73 62) 7 srch6_72 tail6_73
theorem tail6_71 : noC adj6 65 (List.range' 71 64) 8 = true :=
  noC_cons adj6 64 71 (List.range' 72 63) 7 srch6_71 tail6_72
theorem tail6_70 : noC adj6 66 (List.range' 70 65) 8 = true :=
  noC_cons adj6 65 70 (List.range' 71 64) 7 srch6_70 tail6_71
theorem tail6_69 : noC adj6 67 (List.range' 69 66) 8 = true :=
  noC_cons adj6 66 69 (List.range' 70 65) 7 srch6_69 tail6_70
theorem tail6_68 : noC adj6 68 (List.range' 68 67) 8 = true :=
  noC_cons adj6 67 68 (List.range' 69 66) 7 srch6_68 tail6_69
theorem tail6_67 : noC adj6 69 (List.range' 67 68) 8 = true :=
  noC_cons adj6 68 67 (List.range' 68 67) 7 srch6_67 tail6_68
theorem tail6_66 : noC adj6 70 (List.range' 66 69) 8 = true :=
  noC_cons adj6 69 66 (List.range' 67 68) 7 srch6_66 tail6_67
theorem tail6_65 : noC adj6 71 (List.range' 65 70) 8 = true :=
  noC_cons adj6 70 65 (List.range' 66 69) 7 srch6_65 tail6_66
theorem tail6_64 : noC adj6 72 (List.range' 64 71) 8 = true :=
  noC_cons adj6 71 64 (List.range' 65 70) 7 srch6_64 tail6_65
theorem tail6_63 : noC adj6 73 (List.range' 63 72) 8 = true :=
  noC_cons adj6 72 63 (List.range' 64 71) 7 srch6_63 tail6_64
theorem tail6_62 : noC adj6 74 (List.range' 62 73) 8 = true :=
  noC_cons adj6 73 62 (List.range' 63 72) 7 srch6_62 tail6_63
theorem tail6_61 : noC adj6 75 (List.range' 61 74) 8 = true :=
  noC_cons adj6 74 61 (List.range' 62 73) 7 srch6_61 tail6_62
theorem tail6_60 : noC adj6 76 (List.range' 60 75) 8 = true :=
  noC_cons adj6 75 60 (List.range' 61 74) 7 srch6_60 tail6_61
theorem tail6_59 : noC adj6 77 (List.range' 59 76) 8 = true :=
  noC_cons adj6 76 59 (List.range' 60 75) 7 srch6_59 tail6_60
theorem tail6_58 : noC adj6 78 (List.range' 58 77) 8 = true :=
  noC_cons adj6 77 58 (List.range' 59 76) 7 srch6_58 tail6_59
theorem tail6_57 : noC adj6 79 (List.range' 57 78) 8 = true :=
  noC_cons adj6 78 57 (List.range' 58 77) 7 srch6_57 tail6_58
theorem tail6_56 : noC adj6 80 (List.range' 56 79) 8 = true :=
  noC_cons adj6 79 56 (List.range' 57 78) 7 srch6_56 tail6_57
theorem tail6_55 : noC adj6 81 (List.range' 55 80) 8 = true :=
  noC_cons adj6 80 55 (List.range' 56 79) 7 srch6_55 tail6_56
theorem tail6_54 : noC adj6 82 (List.range' 54 81) 8 = true :=
  noC_cons adj6 81 54 (List.range' 55 80) 7 srch6_54 tail6_55
theorem tail6_53 : noC adj6 83 (List.range' 53 82) 8 = true :=
  noC_cons adj6 82 53 (List.range' 54 81) 7 srch6_53 tail6_54
theorem tail6_52 : noC adj6 84 (List.range' 52 83) 8 = true :=
  noC_cons adj6 83 52 (List.range' 53 82) 7 srch6_52 tail6_53
theorem tail6_51 : noC adj6 85 (List.range' 51 84) 8 = true :=
  noC_cons adj6 84 51 (List.range' 52 83) 7 srch6_51 tail6_52
theorem tail6_50 : noC adj6 86 (List.range' 50 85) 8 = true :=
  noC_cons adj6 85 50 (List.range' 51 84) 7 srch6_50 tail6_51
theorem tail6_49 : noC adj6 87 (List.range' 49 86) 8 = true :=
  noC_cons adj6 86 49 (List.range' 50 85) 7 srch6_49 tail6_50
theorem tail6_48 : noC adj6 88 (List.range' 48 87) 8 = true :=
  noC_cons adj6 87 48 (List.range' 49 86) 7 srch6_48 tail6_49
theorem tail6_47 : noC adj6 89 (List.range' 47 88) 8 = true :=
  noC_cons adj6 88 47 (List.range' 48 87) 7 srch6_47 tail6_48
theorem tail6_46 : noC adj6 90 (List.range' 46 89) 8 = true :=
  noC_cons adj6 89 46 (List.range' 47 88) 7 srch6_46 tail6_47
theorem tail6_45 : noC adj6 91 (List.range' 45 90) 8 = true :=
  noC_cons adj6 90 45 (List.range' 46 89) 7 srch6_45 tail6_46
theorem tail6_44 : noC adj6 92 (List.range' 44 91) 8 = true :=
  noC_cons adj6 91 44 (List.range' 45 90) 7 srch6_44 tail6_45
theorem tail6_43 : noC adj6 93 (List.range' 43 92) 8 = true :=
  noC_cons adj6 92 43 (List.range' 44 91) 7 srch6_43 tail6_44
theorem tail6_42 : noC adj6 94 (List.range' 42 93) 8 = true :=
  noC_cons adj6 93 42 (List.range' 43 92) 7 srch6_42 tail6_43
theorem tail6_41 : noC adj6 95 (List.range' 41 94) 8 = true :=
  noC_cons adj6 94 41 (List.range' 42 93) 7 srch6_41 tail6_42
theorem tail6_40 : noC adj6 96 (List.range' 40 95) 8 = true :=
  noC_cons adj6 95 40 (List.range' 41 94) 7 srch6_40 tail6_41
theorem tail6_39 : noC adj6 97 (List.range' 39 96) 8 = true :=
  noC_cons adj6 96 39 (List.range' 40 95) 7 srch6_39 tail6_40
theorem tail6_38 : noC adj6 98 (List.range' 38 97) 8 = true :=
  noC_cons adj6 97 38 (List.range' 39 96) 7 srch6_38 tail6_39
theorem tail6_37 : noC adj6 99 (List.range' 37 98) 8 = true :=
  noC_cons adj6 98 37 (List.range' 38 97) 7 srch6_37 tail6_38
theorem tail6_36 : noC adj6 100 (List.range' 36 99) 8 = true :=
  noC_cons adj6 99 36 (List.range' 37 98) 7 srch6_36 tail6_37
theorem tail6_35 : noC adj6 101 (List.range' 35 100) 8 = true :=
  noC_cons adj6 100 35 (List.range' 36 99) 7 srch6_35 tail6_36
theorem tail6_34 : noC adj6 102 (List.range' 34 101) 8 = true :=
  noC_cons adj6 101 34 (List.range' 35 100) 7 srch6_34 tail6_35
theorem tail6_33 : noC adj6 103 (List.range' 33 102) 8 = true :=
  noC_cons adj6 102 33 (List.range' 34 101) 7 srch6_33 tail6_34
theorem tail6_32 : noC adj6 104 (List.range' 32 103) 8 = true :=
  noC_cons adj6 103 32 (List.range' 33 102) 7 srch6_32 tail6_33
theorem tail6_31 : noC adj6 105 (List.range' 31 104) 8 = true :=
  noC_cons adj6 104 31 (List.range' 32 103) 7 srch6_31 tail6_32
theorem tail6_30 : noC adj6 106 (List.range' 30 105) 8 = true :=
  noC_cons adj6 105 30 (List.range' 31 104) 7 srch6_30 tail6_31
theorem tail6_29 : noC adj6 107 (List.range' 29 106) 8 = true :=
  noC_cons adj6 106 29 (List.range' 30 105) 7 srch6_29 tail6_30
theorem tail6_28 : noC adj6 108 (List.range' 28 107) 8 = true :=
  noC_cons adj6 107 28 (List.range' 29 106) 7 srch6_28 tail6_29
theorem tail6_27 : noC adj6 109 (List.range' 27 108) 8 = true :=
  noC_cons adj6 108 27 (List.range' 28 107) 7 srch6_27 tail6_28
theorem tail6_26 : noC adj6 110 (List.range' 26 109) 8 = true :=
  noC_cons adj6 109 26 (List.range' 27 108) 7 srch6_26 tail6_27
theorem tail6_25 : noC adj6 111 (List.range' 25 110) 8 = true :=
  noC_cons adj6 110 25 (List.range' 26 109) 7 srch6_25 tail6_26
theorem tail6_24 : noC adj6 112 (List.range' 24 111) 8 = true :=
  noC_cons adj6 111 24 (List.range' 25 110) 7 srch6_24 tail6_25
theorem tail6_23 : noC adj6 113 (List.range' 23 112) 8 = true :=
  noC_cons adj6 112 23 (List.range' 24 111) 7 srch6_23 tail6_24
theorem tail6_22 : noC adj6 114 (List.range' 22 113) 8 = true :=
  noC_cons adj6 113 22 (List.range' 23 112) 7 srch6_22 tail6_23
theorem tail6_21 : noC adj6 115 (List.range' 21 114) 8 = true :=
  noC_cons adj6 114 21 (List.range' 22 113) 7 srch6_21 tail6_22
theorem tail6_20 : noC adj6 116 (List.range' 20 115) 8 = true :=
  noC_cons adj6 115 20 (List.range' 21 114) 7 srch6_20 tail6_21
theorem tail6_19 : noC adj6 117 (List.range' 19 116) 8 = true :=
  noC_cons adj6 116 19 (List.range' 20 115) 7 srch6_19 tail6_20
theorem tail6_18 : noC adj6 118 (List.range' 18 117) 8 = true :=
  noC_cons adj6 117 18 (List.range' 19 116) 7 srch6_18 tail6_19
theorem tail6_17 : noC adj6 119 (List.range' 17 118) 8 = true :=
  noC_cons adj6 118 17 (List.range' 18 117) 7 srch6_17 tail6_18
theorem tail6_16 : noC adj6 120 (List.range' 16 119) 8 = true :=
  noC_cons adj6 119 16 (List.range' 17 118) 7 srch6_16 tail6_17
theorem tail6_15 : noC adj6 121 (List.range' 15 120) 8 = true :=
  noC_cons adj6 120 15 (List.range' 16 119) 7 srch6_15 tail6_16
theorem tail6_14 : noC adj6 122 (List.range' 14 121) 8 = true :=
  noC_cons adj6 121 14 (List.range' 15 120) 7 srch6_14 tail6_15
theorem tail6_13 : noC adj6 123 (List.range' 13 122) 8 = true :=
  noC_cons adj6 122 13 (List.range' 14 121) 7 srch6_13 tail6_14
theorem tail6_12 : noC adj6 124 (List.range' 12 123) 8 = true :=
  noC_cons adj6 123 12 (List.range' 13 122) 7 srch6_12 tail6_13
theorem tail6_11 : noC adj6 125 (List.range' 11 124) 8 = true :=
  noC_cons adj6 124 11 (List.range' 12 123) 7 srch6_11 tail6_12
theorem tail6_10 : noC adj6 126 (List.range' 10 125) 8 = true :=
  noC_cons adj6 125 10 (List.range' 11 124) 7 srch6_10 tail6_11
theorem tail6_9 : noC adj6 127 (List.range' 9 126) 8 = true :=
  noC_cons adj6 126 9 (List.range' 10 125) 7 srch6_9 tail6_10
theorem tail6_8 : noC adj6 128 (List.range' 8 127) 8 = true :=
  noC_cons adj6 127 8 (List.range' 9 126) 7 srch6_8 tail6_9
theorem tail6_7 : noC adj6 129 (List.range' 7 128) 8 = true :=
  noC_cons adj6 128 7 (List.range' 8 127) 7 srch6_7 tail6_8
theorem tail6_6 : noC adj6 130 (List.range' 6 129) 8 = true :=
  noC_cons adj6 129 6 (List.range' 7 128) 7 srch6_6 tail6_7
theorem tail6_5 : noC adj6 131 (List.range' 5 130) 8 = true :=
  noC_cons adj6 130 5 (List.range' 6 129) 7 srch6_5 tail6_6
theorem tail6_4 : noC adj6 132 (List.range' 4 131) 8 = true :=
  noC_cons adj6 131 4 (List.range' 5 130) 7 srch6_4 tail6_5
theorem tail6_3 : noC adj6 133 (List.range' 3 132) 8 = true :=
  noC_cons adj6 132 3 (List.range' 4 131) 7 srch6_3 tail6_4
theorem tail6_2 : noC adj6 134 (List.range' 2 133) 8 = true :=
  noC_cons adj6 133 2 (List.range' 3 132) 7 srch6_2 tail6_3
theorem tail6_1 : noC adj6 135 (List.range' 1 134) 8 = true :=
  noC_cons adj6 134 1 (List.range' 2 133) 7 srch6_1 tail6_2
theorem tail6_0 : noC adj6 136 (List.range' 0 135) 8 = true :=
  noC_cons adj6 135 0 (List.range' 1 134) 7 srch6_0 tail6_1

/-- The search: no `8` of the `135` are pairwise adjacent. -/
theorem search6 : noC adj6 136 (List.range 135) 8 = true := by
  rw [List.range_eq_range']; exact tail6_0

lemma condE_of_even (h : Perm (Fin 6)) (x : Fin 6) (hx : Even (minimalPeriod (⇑h) x)) : condE h := by
  refine ⟨x, fun h15 => ?_⟩
  have hd : minimalPeriod (⇑h) x ∣ 15 := isPeriodicPt_iff_minimalPeriod_dvd.1 h15
  have hodd : Odd (minimalPeriod (⇑h) x) := Odd.of_dvd_nat (by decide) hd
  exact (Nat.not_even_iff_odd.2 hodd) hx

lemma Q6_idxOf {g : Perm (Fin 6)} (hg : g ∈ Q6L) : Q6 (Q6L.idxOf g) = g := by
  unfold Q6
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hg)]
  exact List.getElem_idxOf _

/-- **`ECI(A₆) ≤ 8`.** -/
theorem A6_le_8 (E : Finset (Perm (Fin 6))) (hE : IsECI E) (hA : ∀ a ∈ E, Perm.sign a = 1) :
    E.card ≤ 8 := by
  by_contra hc
  have hc' : 8 < E.card := not_le.1 hc
  obtain ⟨a, ha⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
  set E' := E.image (fun x => a⁻¹ * x) with hE'
  have hinj : Function.Injective (fun x : Perm (Fin 6) => a⁻¹ * x) := mul_right_injective a⁻¹
  have hcard : E'.card = E.card := Finset.card_image_of_injective _ hinj
  have h1 : (1 : Perm (Fin 6)) ∈ E' := Finset.mem_image.2 ⟨a, ha, by simp⟩
  have hE'eci : IsECI E' := by
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have hne : x' ≠ y' := fun h => hxy (by rw [h])
    have := hE x' hx' y' hy' hne
    simpa [mul_assoc] using this
  have hsign : ∀ x ∈ E', Perm.sign x = 1 := by
    intro x hx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    rw [map_mul, map_inv, hA a ha, hA x' hx']; rfl
  have hmem : ∀ x ∈ E', x ≠ 1 → x ∈ Q6L := by
    intro x hx hx1
    obtain ⟨z, hz⟩ := hE'eci 1 h1 x hx (Ne.symm hx1)
    rw [inv_one, one_mul] at hz
    exact mem_Q6L x (hsign x hx) (condE_of_even x z hz)
  set R := E'.erase 1 with hR
  have hRmem : ∀ x ∈ R, x ∈ Q6L := fun x hx =>
    hmem x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  set T := R.image (fun x => Q6L.idxOf x) with hT
  have hTinj : Set.InjOn (fun x => Q6L.idxOf x) (R : Set (Perm (Fin 6))) := by
    intro x hx y hy hxy
    have hx' := Q6_idxOf (hRmem x hx)
    have hy' := Q6_idxOf (hRmem y hy)
    simp only at hxy
    rw [← hx', ← hy', hxy]
  have hTcard : T.card = E'.card - 1 := by
    rw [hT, Finset.card_image_of_injOn hTinj, hR, Finset.card_erase_of_mem h1]
  obtain ⟨T8, hT8, hT8c⟩ := Finset.exists_subset_card_eq (show 8 ≤ T.card by omega)
  have hTprop : ∀ i ∈ T8, ∃ x ∈ R, Q6 i = x ∧ i < 135 := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hT8 hi)
    refine ⟨x, hx, Q6_idxOf (hRmem x hx), ?_⟩
    have := List.idxOf_lt_length_of_mem (hRmem x hx)
    have hl : Q6L.length = 135 := by rfl
    omega
  set S := T8.sort (· ≤ ·) with hS
  have hSlen : S.length = 8 := by rw [hS, Finset.length_sort, hT8c]
  have hSmem : ∀ i, i ∈ S ↔ i ∈ T8 := fun i => Finset.mem_sort _
  have hSlt : S.Pairwise (· < ·) :=
    ((Finset.pairwise_sort T8 (· ≤ ·)).and (Finset.sort_nodup T8 (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hSsub : S.Sublist (List.range 135) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (Finset.sort_nodup T8 _)
      intro i hi
      obtain ⟨-, -, -, h⟩ := hTprop i ((hSmem i).1 hi)
      exact List.mem_range.2 h
    · exact Finset.pairwise_sort T8 _
    · exact List.pairwise_lt_range.imp le_of_lt
  have hSadj : S.Pairwise (fun a b => adj6 a b = true) := by
    refine hSlt.imp_of_mem ?_
    intro i j hi hj hij
    obtain ⟨x, hx, hxi, hi135⟩ := hTprop i ((hSmem i).1 hi)
    obtain ⟨y, hy, hyj, hj135⟩ := hTprop j ((hSmem j).1 hj)
    rw [adj6_spec i j hi135 hj135, decide_eq_true_iff, hxi, hyj]
    have hxy : x ≠ y := by
      intro hxy
      apply (ne_of_lt hij)
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 (hT8 ((hSmem i).1 hi))
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 (hT8 ((hSmem j).1 hj))
      rw [Q6_idxOf (hRmem x0 hx0)] at hxi
      rw [Q6_idxOf (hRmem y0 hy0)] at hyj
      rw [hxi, hyj, hxy]
    obtain ⟨z, hz⟩ := hE'eci x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    exact condE_of_even _ z hz
  exact noC_sound adj6 136 (List.range 135) 8 search6 S hSsub hSadj hSlen

/-- **`M(6) = 16`**: every ECI family in `S₆` has at most `16` members. -/
theorem M6_le (F : Finset (Perm (Fin 6))) (hF : IsECI F) : F.card ≤ 16 := by
  obtain ⟨E, hE, hA, hc⟩ := halve F hF (i := 0) (j := 1) (by decide)
  have := A6_le_8 E hE hA
  omega

end ECI
