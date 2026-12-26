import Kit.Step

/-!
# Printing a block

The commands of `PTBState.cmds` as JSON, and as `sui client ptb` arguments, so that a block a proof is about can be
run on testnet or devnet.
-/

namespace Kit

def jsonStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def Arg.json : Arg → String
  | .input i => "{\"input\":" ++ toString i ++ "}"
  | .result c s => "{\"result\":" ++ toString c ++ ",\"sub\":" ++ toString s ++ "}"

def Arg.ptb : Arg → String
  | .input i => "@" ++ toString i
  | .result c s => toString c ++ "," ++ toString s

def Cmd.toJson : Cmd → String
  | .splitCoins c amounts =>
    "{\"cmd\":\"SplitCoins\",\"coin\":" ++ c.json ++ ",\"amounts\":[" ++ ",".intercalate (amounts.map toString) ++ "]}"
  | .mergeCoins d srcs =>
    "{\"cmd\":\"MergeCoins\",\"dst\":" ++ d.json ++ ",\"sources\":[" ++ ",".intercalate (srcs.map Arg.json) ++ "]}"
  | .transferObjects objs r =>
    "{\"cmd\":\"TransferObjects\",\"objects\":[" ++ ",".intercalate (objs.map Arg.json) ++ "],\"recipient\":" ++
      jsonStr (toString r) ++ "}"
  | .moveCall m f obj args =>
    "{\"cmd\":\"MoveCall\",\"module\":" ++ jsonStr m ++ ",\"function\":" ++ jsonStr f ++ ",\"object\":" ++ obj.json ++
      ",\"args\":[" ++ ",".intercalate (args.map toString) ++ "]}"

def cmdsJson (cmds : List Cmd) : String := "[" ++ ",".intercalate (cmds.map Cmd.toJson) ++ "]"

def Cmd.toPtb : Cmd → String
  | .splitCoins c amounts => "split-coins " ++ c.ptb ++ " [" ++ ",".intercalate (amounts.map toString) ++ "]"
  | .mergeCoins d srcs => "merge-coins " ++ d.ptb ++ " [" ++ ",".intercalate (srcs.map Arg.ptb) ++ "]"
  | .transferObjects objs r => "transfer-objects [" ++ ",".intercalate (objs.map Arg.ptb) ++ "] @" ++ toString r
  | .moveCall m f obj args =>
    "move-call " ++ m ++ "::" ++ f ++ " " ++ obj.ptb ++ " " ++ ",".intercalate (args.map toString)

def ptbScript (s : PTBState) : String :=
  "sui client ptb \\\n  " ++ "\\\n  ".intercalate (s.cmds.map Cmd.toPtb) ++ " \\\n  --gas-budget 100000000"

end Kit
