
let show env sigma e1 = 
  let _p = Printer.pr_econstr_env env sigma e1 in 
  Feedback.msg_debug (_p);
  ()